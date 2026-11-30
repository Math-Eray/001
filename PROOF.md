# OEIS A063880: status of `mod_216_of_a`

## Summary

**`mod_216_of_a` is NOT proved here.** It is an open problem, and no informal proof of it
is known. This project proves everything around it, and shows that the open theorem is
*equivalent* to one explicit statement (`ExponentPinning`). All of the remaining difficulty
sits in that statement.

Everything listed as proved below compiles with Lean 4.33.1 and the Mathlib revision pinned
by google-deepmind/formal-conjectures (`0df444a3`). None of it uses `sorry`, and
`#print axioms` reports only `[propext, Classical.choice, Quot.sound]`.

## The statement

For `n > 0`, let `σ(n)` be the sum of all divisors of `n`. Let `usigma(n)` be the sum of
its *unitary* divisors, meaning the divisors `d` with `gcd(d, n/d) = 1`. The sequence A063880
consists of the `n` with `σ(n) = 2 · usigma(n)`; the smallest is `108 = 2² · 3³`.

The conjecture `mod_216_of_a` says that every such `n` satisfies `n ≡ 108 (mod 216)`.

## Is there an existing proof?

No. On OEIS, the congruence mod 216 is an empirical observation (Ralf Stephan, 2003),
checked numerically up to about 10⁷. Amiram Eldar (2024) proved two results:

* every term is a primitive (powerful) term times a coprime squarefree number;
* if `n ≡ 108 (mod 216)` is a term, then `n/108` is squarefree and coprime to 6.

The second result goes in the *opposite* direction from the conjecture. The description
"all terms are `108 · s`" is explicitly conditional on 108 being the only primitive term,
which has been checked only up to 10¹⁸.

## What is proved (`MathProof/A063880.lean`)

| Lemma | Content |
|---|---|
| `usigma_mul` | `usigma` is multiplicative. The proof is a bijection `d ↦ (gcd d a, gcd d b)` between unitary divisors of `ab` and pairs of unitary divisors. |
| `unitaryDivisors_prime_pow`, `usigma_prime_pow` | The unitary divisors of `p^k` are `1` and `p^k`, so `usigma(p^k) = 1 + p^k`. |
| `usigma_eq_prod`, `sigma_eq_prod` | Product formulas over the prime factorization. |
| `A_iff_prod` | **Step 1.** `A n ↔ ∏ σ(p^k) = 2 · ∏ (1 + p^k)`. |
| `not_squarefree_of_A` | No term is squarefree, because in that case `σ = usigma`. |
| `mod_216_eq_108_iff` | **Step 3.** For `n ≠ 0`: `n % 216 = 108 ↔ v₂(n) = 2 ∧ 27 ∣ n`. |
| `mod_216_iff_exponentPinning` | `(∀ n, A n → n % 216 = 108) ↔ ExponentPinning`. |
| `mod_216_of_a_of_exponentPinning` | The target theorem, assuming `ExponentPinning`. |

## The open step

```lean
def ExponentPinning : Prop := ∀ n, A n → n.factorization 2 = 2 ∧ 27 ∣ n
```

Note that `v₃(n) = 3` is not needed; `27 ∣ n` is enough.

### Why the suggested valuation argument does not close it

Write `r(p, e) = σ(p^e) / (1 + p^e)`. Then `r(p, 1) = 1`, and for `e ≥ 2` we have
`1 + p/(p²+1) ≤ r(p, e) < p/(p−1)`. The condition `A n` says that the product of
`r(p, e)` over the prime powers of `n` with `e ≥ 2` equals exactly 2.

* **Size bounds are not enough.** `∏ (1 + 1/p)` over the primes diverges, so these bounds
  do not limit how many odd primes can appear squared (or to a higher power).
* **2-adic valuations give one identity, not the answer.** For odd `p`, LTE gives
  `v₂(σ(p^e)) − v₂(1 + p^e) = v₂(e+1) − 1` when `e` is odd, and `−1` when `e` is even.
  Also, `σ(2^e)` and `1 + 2^e` are both odd. Comparing 2-adic valuations of both sides
  therefore gives

  `Σ_{p odd, e odd} (v₂(e+1) − 1) = 1 + #{p odd : e even}`.

  This is a genuine constraint, but it does not force `v₂(n) = 2`. It does not even force
  `n` to be even.
* Ruling out odd solutions is a problem of the same type as the odd perfect number problem
  (`σ(n) = 2n`).

## Suggested next steps

1. Formalize the 2-adic identity above as a lemma.
2. Prove a restricted case: if the powerful part of `n` has at most two distinct primes,
   then it equals `2² · 3³`. This should be reachable with the size bounds plus
   divisibility.
3. Attack the general case with prime-chasing methods (Zsigmondy primitive divisors), as
   in the literature on odd perfect and unitary perfect numbers. This is research, not
   formalization.

## Build

```
lake build                      # builds MathProof (compiles the Mathlib subset from source)
lake env lean Axioms.lean       # #print axioms for the main lemmas
```
