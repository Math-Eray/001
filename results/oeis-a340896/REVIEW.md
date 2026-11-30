# REVIEW — OEIS A340896

Independent verification by Muse (the repository owner's assistant), 2026-11-29.
The Lean proof was produced by Claude (Anthropic) at the owner's direction.

## Statement fidelity

The OEIS conjecture (A340896, COMMENTS): "row n includes n^2 if and only if n is a
power of a prime number (A000961)". Row n of the triangle contains the multiples of n
with fewer than twice as many divisors as n; n² is a multiple of n, so membership of
n² is exactly τ(n²) < 2·τ(n). The formalized statement is therefore the conjecture:

```lean
theorem a340896 (n : ℕ) (hn : 0 < n) :
    (n ^ 2).divisors.card < 2 * n.divisors.card ↔ n = 1 ∨ IsPrimePow n
```

Mathlib's `IsPrimePow` excludes 1; A000961 includes it, and the left side holds at
n = 1, hence the `n = 1 ∨` disjunct. Without it the statement would be false at n = 1.

## Checks performed

- Source audit of `A340896.lean` (112 lines): no `sorry`, `admit`, `native_decide`,
  custom `axiom`, or `sorryAx` anywhere in the file or its axiom-check script.
- Build log (`lake build --wfail`, toolchain leanprover/lean4:v4.33.1, Mathlib
  0df444a3 — the revision pinned by google-deepmind/formal-conjectures):
  completed successfully with no warnings.
- `#print axioms a340896`, both in the build log and in a separate axiom-check run:
  `[propext, Classical.choice, Quot.sound]` — the three standard axioms only.
  Any hidden `sorry` in the dependency chain would have added `sorryAx`.
- Line-by-line audit of the mathematical argument: τ(n) = ∏(e_p + 1) and
  τ(n²) = ∏(2e_p + 1) over the prime factors; |S| = 0 and |S| = 1 cases are direct;
  for |S| ≥ 2 the termwise inequality 3(e_p + 1) ≤ 2(2e_p + 1) (equivalent to
  e_p ≥ 1) gives 3^|S|·τ(n) ≤ 2^|S|·τ(n²), and 2·2^|S| < 3^|S| then yields
  2τ(n) < τ(n²). The right side is matched to |S| ≤ 1 via Mathlib's
  `isPrimePow_iff_card_primeFactors_eq_one`. All steps verified.
- Numerical cross-check: the equivalence holds for all n ≤ 3000 (owner's assistant)
  and n ≤ 5000 (the run's own sanity script).

## Caveat

The build was not re-run on the reviewer's machine (the Mathlib prebuilt cache
could not be downloaded through the local proxy). Verification rests on the source
audit, the proof-term axiom report, and the run's build log. The axiom report is
the decisive artifact: it is produced by the Lean kernel and cannot list only the
standard axioms if any part of the proof were incomplete.

## Status

✅ **Solved and Lean-verified.** This is a complete proof of the A340896 conjecture
as stated on the OEIS page (checked 2026-11-29; the page still labels it a
conjecture). The argument is elementary; whether it already exists in the
literature as folklore was not established — the write-up makes no priority claim
beyond the formalization.
