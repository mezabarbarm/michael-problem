# Lean formalization of the independence of Michael’s problem

The numbering below follows the [earlier manuscript](https://github.com/mezabarbarm/michael-problem/blob/68137df6ef7bd42bc21e3c9f1ca14bbe8ab19184/michael.tex#L1490).
The formalization proves the main independence result. Its second forcing
uses an ultrafilter under CH. The [current manuscript](../michael.tex#L1495)
uses an ideal in ZFC and adds applications in Section 4 that are outside
the scope of this formalization.

The main entry point for Theorem 1.1 is [`Michael/Article/Main.lean`](Michael/Article/Main.lean).
The declaration `theorem_1_1` gives a single forcing with both the
cardinal and topological conclusions. The sentence `HeadlineF` expresses
this assertion in the language of set theory. The declaration
`zfcCH_models_headline` establishes that every model of ZFC + CH
satisfies it.

For the independence statements, start with
[`Michael/Model/GroundMichaelIndependence.lean`](Michael/Model/GroundMichaelIndependence.lean). The declarations
`michael_independent_satisfiability` and `michael_hilbert_independence`
give the semantic and syntactic conclusions, respectively.

## Reading the proof

Paths in this section are relative to `Michael/`.

- **The first compact set.** In [`Article/First.lean`](Michael/Article/First.lean), `theorem_1_5`
  uses the identity floor. For the parameterized construction see
  `lemma_3_1` and `bound_tree` in the same file and `insertion_compact`
  in [`First/GroundInsertionRealizeCompact.lean`](Michael/First/GroundInsertionRealizeCompact.lean).
- **The second compact set.** Under CH, [`Ultra/GroundFullUltrafilter.lean`](Michael/Ultra/GroundFullUltrafilter.lean)
  constructs the ultrafilter. In [`Ultra/GroundSlowTail.lean`](Michael/Ultra/GroundSlowTail.lean),
  `slow_compact_after_laver` handles the interpretation of the compact
  set after further forcing with the Laver property. For each point
  the ground-model floor is chosen before the ground-model delay.
- **The iteration.** See [`Model/GroundSumTagCuts.lean`](Michael/Model/GroundSumTagCuts.lean) for the choice of
  stages in the lottery iteration, [`Model/GroundMichaelAssemblySecondClosed.lean`](Michael/Model/GroundMichaelAssemblySecondClosed.lean)
  for `both_compact_cuts` and [`Model/GroundMichaelAssembly.lean`](Michael/Model/GroundMichaelAssembly.lean) for the
  final argument.

Section 6 of the earlier manuscript gives a shorter index. The correspondence
is at the level of statements and constructions. The exposition sometimes
combines several formal results into one argument. Some additional lemmas
in `Article/` isolate intermediate arguments under explicit hypotheses.
For example, [`Article/NamedAppendix.lean`](Michael/Article/NamedAppendix.lean) states criteria involving
`ProperName`. The proof of `theorem_1_1` verifies the iteration it uses
from ZFC + CH. Its statement requires no such additional hypothesis.
The comparison with the Laver model in Section 5 is a separate
observation in the earlier manuscript.

## Reproducing the checks

From the repository root, run `cd lean`. Run all commands below in
this directory, which contains `lakefile.lean`. Use Python 3.9 or later
and replace `python` with `python3` if needed.

For a quick integrity check, run

    python -B verify_article.py --sources

This checks hashes and the local import graph and scans the Michael
sources and audit files for proof shortcuts. It does not run Lean.

For the full check, install Git and Lean 4.36.0 with Lake, as pinned in
`lean-toolchain`. The first run needs network access for the pinned
mathlib revision, its dependencies and the build cache. Run

    python -B verify_article.py --cache

If the dependencies and cache are already available, run

    python -B verify_article.py

The script builds 85 targets with their dependencies, invokes
`leanchecker` separately for each target and runs `AuditMichaelCampaignR9.lean`,
`AuditArticle.lean` and `AuditContinuation.lean`. It checks 77 axiom reports
against the list `propext`, `Classical.choice` and `Quot.sound`.
The original `verify.sh` covers the targets in `modules.txt` only.

## Sources

- `sources.sha256` lists the 752 Michael modules of the original
  December 13, 2026 certificate. `modules.txt` lists its 43 replay targets.
- The article supplement adds 42 modules in `Michael/Article/`.
  `supplement.sha256` covers these and the verification files.
- [`vendor/BVA/`](vendor/BVA/) contains the 43 required BooleanValuedAnalysis sources
  by Steven Sabean, together with their [Apache 2.0 license](vendor/BVA/LICENSE), the upstream
  revision and hashes in [`manifest.json`](vendor/BVA/manifest.json), and the Lean 4.36 compatibility
  [patch](vendor/BVA/lean-4.36.patch). The patch is already applied.
