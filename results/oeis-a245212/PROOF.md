# OEIS A245212 — partial result (honest status)

Status as of 2026-11-29: **partially Lean-verified (🟡)**. Unrefereed note.

## Statement
With τ(n) = number of divisors of n and σ(n) = sum of divisors of n, define
a(n) = n·τ(n) − Σ_{d∣n, d<n} d·τ(d).
Conjecture (formal-conjectures `OeisA245212.conjecture`, research open):
for n ≥ 1, a(n) = σ(n) if and only if n is a power of 2.

## What is proved (Lean, only standard axioms: propext, Classical.choice, Quot.sound)
- The direction n = 2^k ⟹ a(n) = σ(n), via the identity Σ_{i<k} (i+1)·2^i = (k−1)·2^k + 1
  (lemma `a_two_pow`, assembled as `a_eq_sigma_of_eq_two_pow`).
- The rewrite a(n) = 2n·τ(n) − Σ_{d∣n} d·τ(d) (lemma `a_eq`).
- The reduction identity a(n) − σ(n) = Σ_{d∣n} (n/d)·(2d − 1 − σ(d)), formalized
  (lemma `a_sub_sigma_eq_sum`).
- Prime-power difference formula: a(p^e) − σ(p^e) = (p−2)·Σ_{k<e} (k+1)·p^k, formalized
  (lemma `a_sub_sigma_prime_pow`), and with it the conjecture fully settled for
  prime powers: a(p^e) = σ(p^e) implies e = 0 or p = 2
  (lemma `eq_of_a_prime_pow_eq_sigma`).

## What is NOT proved, and why
The forward direction (a(n) = σ(n) ⟹ n = 2^k) is open; the Lean file keeps one
`sorry` there, and `#print axioms` on the full conjecture lists `sorryAx`.

An earlier roadmap for this entry claimed a is multiplicative. That is false:
a(6) = 13 ≠ 15 = a(2)·a(3) (checked in Lean by `decide`, lemma `a_six_ne_mul`).
Likewise a(n) ≥ σ(n) fails in general: a(12) = 25 < 28 = σ(12).

Correct reduction (now formalized in Lean as `a_sub_sigma_eq_sum`; previously
verified numerically for n ≤ 2·10^5 by the original report and independently
re-verified for n ≤ 2000 in review):
    a(n) − σ(n) = Σ_{d∣n} (n/d)·h(d),   where h(d) = 2d − 1 − σ(d).
h(d) = 0 exactly for almost perfect numbers d (σ(d) = 2d − 1). Whether any almost
perfect number is not a power of 2 is a famous open problem, and the sum above can
cancel across divisors, so the forward direction is entangled with that problem.
No counterexample to the conjecture exists for n ≤ 2·10^7 (brute force, original report).

## Literature check (2026-11-29, before any submission)
- The decomposition a(n) = A038040(n) − A245211(n) = 2·(n·τ(n)) − Σ_{d∣n} d·τ(d) is
  OEIS A245212's own FORMULA entry — it is NOT claimed as new here.
- The reduction identity a(n) − σ(n) = Σ_{d∣n} (n/d)·(2d − 1 − σ(d)): no prior
  publication found (OEIS A245212/A245211/A245213/A245214, arXiv, MO/MSE searched).
  This is the note's main mathematical selling point.
- The link between the forward direction and almost-perfect-type zeros
  (h(d) = 2d − 1 − σ(d) = 0): no prior publication found. It is an entanglement,
  NOT an equivalence — the sum can cancel across divisors — and must be worded
  that way.
- The prime-power difference formula: not found in print, but its ingredients
  (the local sums H_a(x) = Σ_{j≤a} (j+1)x^j) appear in a 2026 Zenodo record on the
  sister sequence A245211 and must be cited; Eldar's A245214 local factor (2024)
  concerns the sign of a(n), a different quantity.
- The power-of-two direction: not separately published; elementary, weak novelty.
- The Lean formalization itself appears to be unoccupied territory: prior work on
  this Krizek sequence family is paper/computational only.

## Files
- `245212.lean` — the Lean development (based on formal-conjectures commit d0fda09).
- `PROOF-original.md` — the original run report this entry is based on.
- `REVIEW.md` — independent review notes.
