# research/a063880 — persistent research state

Resume order: the master prompt (`F:\ray\A063880_Research_Master_Prompt.md`), then `STATE.json`, `BASELINE.md`,
`OPEN_OBLIGATIONS.md`, `THEOREM_REGISTRY.json`, `FAILURE_MEMORY.json`, the latest `RESEARCH_LOG.md` entry, and then the
relevant proofs.

* `VERIFIED_LEMMAS/`: audited paper proofs (A2, A4, A5, B1, B2, C1).
* `CANDIDATE_PROOFS/`: F2 compactness/termination theorems.
* `scripts/`: exact tools.
  * `a063880lib.py`: arithmetic, A2, B1.
  * `two_last.py`: A5.
  * `search_100_91_e23.py`: Track A.
  * `f2_search.py`: F2, fixed exponents.
  * `f2_class_search.py`: F2, whole 2-adic classes.
  * `rigorous_target.py`: the repo script with the target parametrised.
  * Tests: `test_lib.py`, `test_two_last.py`.
* `COMPUTATION_CERTIFICATES/`: run outputs and Lean axiom printouts.
* `lean/`: axiom-check drivers. The Lean sources live in the repo at `MathProof/A063880H1Adapter.lean` and
  `MathProof/A063880LastPrime.lean`.

Environment: `export PATH="$HOME/.elan/bin:$PATH"`; build a file with `lake env lean <file>` from the repo root; run
Python with `python -I`.
