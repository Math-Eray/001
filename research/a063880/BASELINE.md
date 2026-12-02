# BASELINE (session 1, 2026-12-02)

## Repository
* Clone: `https://github.com/Math-Eray/001` → `F:\ray\001`
* Baseline commit: `4de3aa8d77d4e2b59cb9816e2a0cdc8f73ce7763` (2026-12-02 01:17:29 +0000,
  "Erdos-Straus: Gauss-composition Type I ...").  Clean clone; no local edits outside `research/`.
* Local work branch: `research/a063880-session1` (nothing committed/pushed; nothing published).
* `lean-toolchain`: `leanprover/lean4:v4.33.1`.

## Tools (this device: Windows 11, Git-Bash + PowerShell)
| tool | status |
|---|---|
| Python | 3.8.2 (`python -I`), stdlib `fractions`; sympy installed via pip this session (not used in proofs) |
| gcc | 12.4.0 (cygwin); **no GMP headers** |
| Lean / Lake | elan installed this session (`~/.elan`), toolchain v4.33.1 downloaded; Mathlib cache via `lake exe cache get` (see `CHECKPOINTS/lake_cache_get.log`) |
| SageMath / PARI | not available |

## Files read (this session)
`README` (listing), `docs/A063880-status.md`, `docs/A063880-summary.md`, `docs/A063880-progress-report.md`
(§2–4), `docs/A063880.md` (§ on 100/91 and odd search), `docs/A063880-F1-impossibility.md` (full),
`scripts/a063880_rigorous_odd.py` (full), `MathProof/A063880.lean` (definitions + theorem list),
`MathProof/A063880Even3.lean` (main three-prime theorem), upstream
`formal-conjectures/FormalConjectures/OEIS/63880.lean` (full, saved in `LITERATURE/upstream/`).
Not yet read in full: sparsity doc, explicit-structure doc, k3 docs, InfF1/Bounds/Structure Lean files, papers.

## Mathematical statement
`σ(n) = 2σ*(n) ⇒ n ≡ 108 (mod 216)`; equivalently the only powerful core `c` with `R(c) = σ(c)/σ*(c) = 2`
is `108` (repo, Lean). Splits: odd cores (target 2); even with `a ≥ 3` (target `1+3/N`); `a = 2`:
`v₃ = 3` done, `v₃ ≥ 4` impossible, `v₃ = 2` → `R(t) = 100/91` (t coprime to 6), `3 ∤ core` → target `10/7`.

## Status of repo claims after this session's audit (details: THEOREM_REGISTRY.json)
* Odd core has ≥ 6 primes: **reproduced** (`rigorous_odd.py 5`: 2,257,793 nodes, 0 degenerate, 129.7 s).
  The exponent-cap `> 40 → return` sits only inside the degenerate branch (`hi == TARGET`) and the
  degenerate counter is 0 for k ≤ 5, so the cap never fired: the k ≤ 5 searches are complete.
  Remaining caveat: completeness relies on the interval logic, which was re-read and found correct
  (see REVIEW_REPORTS/audit_rigorous_odd.md).
* Everything else: REPORTED (not independently re-derived yet), except items listed as audited in the registry.

## External sources (accessed 2026-12-02)
* OEIS A063880: accessible. Eldar (Aug 31 2024): primitive terms are powerful; only primitive term < 10^18 is 108.
* Left to Solve main problem + subtree: accessible; see EXTERNAL_RESEARCH_COMPARISON.md.
* formal-conjectures `63880.lean`: accessible (last change 2026-10-29, sha d9f6ffa8).
