#!/usr/bin/env bash
set -euo pipefail
mapfile -t paths < "${1:-modules.txt}"
mods=()
for path in "${paths[@]}"; do
  mod="${path%.lean}"
  mods+=("${mod//\//.}")
done
python3 - "${paths[@]}" <<'PYTHON'
import pathlib, re, sys
for source in sys.argv[1:]:
    # Strip nested block comments, line comments and strings before scanning.
    src = pathlib.Path(source).read_text()
    token = re.compile(r'/\-|\-/|--[^\n]*|"(?:\\.|[^"\\])*"', re.S)
    start=0
    depth=0
    useful=[]
    for m in token.finditer(src):
        if depth == 0:
            useful.append(src[start:m.start()])
        if m.group() == '/-':
            depth += 1
        elif m.group() == '-/' and depth:
            depth -= 1
        start=m.end()
    if not depth:
        useful.append(src[start:])
    if re.search(r'\b(?:sorryAx|sorry|admit|axiom|unsafe|native_decide)\b', ' '.join(useful)):
        raise SystemExit(f'Proof shortcut or unchecked declaration: {source}')
PYTHON
lake build "${mods[@]}"
for mod in "${mods[@]}"; do lake env leanchecker --verbose "$mod"; done
audit="${2:-AuditMichaelCampaignR9.lean}"
log="${AXIOM_LOG:-verification-axioms.log}"
lake env lean "$audit" | tee "$log"
python3 - "$audit" "$log" <<'PYTHON'
import pathlib, re, sys

audit, log = (pathlib.Path(p).read_text() for p in sys.argv[1:])
expected = re.findall(r'(?m)^\s*#print\s+axioms\s+([\w.]+)\s*$', audit)
records = re.findall(r"(?m)^'([^'\n]+)' depends on axioms:\s*\[([^\]]*)\]", log)
allowed = {"propext", "Classical.choice", "Quot.sound"}
if not expected or len(records) != len(expected):
    sys.exit(f"Incomplete axiom audit: {len(records)} reports for {len(expected)} declarations")
for target, (actual, items) in zip(expected, records):
    if actual != target and not actual.endswith("." + target):
        sys.exit(f"Unexpected audited declaration: {actual} (expected {target})")
    axioms = {item.strip() for item in items.split(",") if item.strip()}
    if axioms - allowed:
        sys.exit(f"Unexpected axioms for {actual}: {sorted(axioms - allowed)}")
print(f"Axiom allowlist verified for {len(records)} declarations.")
PYTHON
