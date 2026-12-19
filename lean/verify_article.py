"""Build and audit the original targets and both article supplements (Python 3.9+)."""
from graphlib import TopologicalSorter
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ORIGINAL = "AuditMichaelCampaignR9.lean"
ARTICLE = "AuditArticle.lean"
CONTINUATION = "AuditContinuation.lean"
AUDITS = (ORIGINAL, ARTICLE, CONTINUATION)
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(name):
    return (ROOT / name).read_text(encoding="utf-8")


def check_hash(p, digest):
    p = ROOT / p
    require(p.is_file(), f"Missing file {p}")
    require(hashlib.sha256(p.read_bytes()).hexdigest() == digest, f"Hash mismatch in {p}")


def scan(p):
    # Same lexical exclusions and forbidden words as in verify.sh.
    src = read(p)
    token = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    start = depth = 0
    useful = []
    for match in token.finditer(src):
        if depth == 0:
            useful.append(src[start:match.start()])
        if match.group() == '/-':
            depth += 1
        elif match.group() == '-/' and depth:
            depth -= 1
        start = match.end()
    require(not depth, f"Unclosed comment in {p}")
    useful.append(src[start:])
    forbidden = r'\b(?:sorryAx|sorry|admit|axiom|unsafe|native_decide)\b'
    require(not re.search(forbidden, ' '.join(useful)), f"Check {p} for proof shortcuts")


def manifest(name):
    files = []
    for line in read(name).splitlines():
        digest, p = line.split(maxsplit=1)
        check_hash(p, digest)
        files.append(p)
    return files


def targets():
    base = read("modules.txt").splitlines()
    extra = sorted(p.relative_to(ROOT).as_posix() for p in
                   (ROOT / "Michael/Article").glob("*.lean"))
    return [name[:-5].replace("/", ".") for name in base + extra]


def sources():
    original = manifest("sources.sha256")
    extra = manifest("supplement.sha256")
    bva = json.loads(read("vendor/BVA/manifest.json"))["files"]
    for item in bva:
        check_hash("vendor/BVA/" + item["path"], item["sha256"])
    actual = {p.relative_to(ROOT).as_posix() for p in (ROOT / "Michael").rglob("*.lean")}
    require(set(original) | {p for p in extra if p.startswith("Michael/")} == actual,
            "Michael module list differs from the manifests")
    graph = {}
    for p in sorted(actual | set(AUDITS)):
        scan(p)
        imports = re.findall(r"(?m)^(?:public )?import Michael\.([\w.]+)", read(p))
        graph[p] = {"Michael/" + mod.replace(".", "/") + ".lean" for mod in imports}
        require(graph[p] <= actual, f"Unresolved Michael import in {p}")
    list(TopologicalSorter(graph).static_order())
    require(len(original) == 752 and len(bva) == 43 and len(read("modules.txt").splitlines()) == 43,
            "Incomplete original certificate")
    require(len(actual) == 794 and len(targets()) == len(set(targets())) == 85,
            "Incomplete article supplement or duplicate target")
    require(all(t.replace(".", "/") + ".lean" in actual for t in targets()),
            "Missing target source")
    print(f"Hashes OK for {len(original)} original modules, {len(bva)} BVA modules,"
          f" {len(extra)} supplemental files. Lexical and import checks OK for {len(graph)} files.", flush=True)


def check_report(audit, log):
    expected = re.findall(r'(?m)^\s*#print\s+axioms\s+([\w.]+)\s*$', read(audit))
    log = re.sub(r"(?m)^'([^'\n]+)' does not depend on any axioms\s*$",
                 r"'\1' depends on axioms: []", log)
    records = re.findall(r"(?m)^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", log)
    require(expected and len(records) == len(expected), f"Incomplete axiom report for {audit}")
    for target, (name, uses) in zip(expected, records):
        require(name == target or name.endswith("." + target), f"Expected {target}, got {name}")
        rejected = {s.strip() for s in uses.split(",") if s.strip()} - ALLOWED
        require(not rejected, f"Unexpected axioms for {name} {sorted(rejected)}")
    print(f"{audit} OK for {len(records)} axiom reports.", flush=True)


def run_checked(cmd):
    p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                       encoding="utf-8", errors="replace")
    print(p.stdout, end="", flush=True)
    require(p.returncode == 0, f"Exit {p.returncode} for {cmd}")
    return p.stdout


def replay():
    # Use one fresh process per target as in the original Bash script.
    os.environ["LEAN_NUM_THREADS"] = "1"
    for target in targets():
        result = run_checked(["leanchecker", "--verbose", target])
        require(f"replaying {target}" in result.splitlines(), f"Missing replay of {target}")
    for audit in AUDITS:
        check_report(audit, run_checked(["lean", "-j", "1", audit]))


def main():
    os.chdir(ROOT)
    os.environ["LEAN_NUM_THREADS"] = "1"
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--sources", action="store_true", help="only verify sources")
    args.add_argument("--cache", action="store_true", help="download required mathlib cache")
    args.add_argument("--in-lake", action="store_true", help=argparse.SUPPRESS)
    opt = args.parse_args()
    if opt.in_lake:
        replay()
        return
    sources()
    if opt.sources:
        return
    version = run_checked(["lean", "--version"])
    require(re.search(r"version 4\.36\.0(?:,|\s|\))", version),
            "Use the Lean version in lean-toolchain")
    if opt.cache:
        modules = set()
        for folder in ("Michael", "vendor/BVA/BooleanValuedAnalysis"):
            for path in Path(folder).rglob("*.lean"):
                modules.update(re.findall(r'(?m)^(?:public )?import (Mathlib\.[\w.]+)',
                                          path.read_text(encoding="utf-8")))
        require(modules, "No mathlib imports found")
        subprocess.run(["lake", "exe", "cache", "get", *sorted(modules)], check=True)
    subprocess.run(["lake", "build", *targets()], check=True)
    subprocess.run(["lake", "env", sys.executable, "-B", str(Path(__file__).resolve()),
                    "--in-lake"], check=True)


if __name__ == "__main__":
    main()
