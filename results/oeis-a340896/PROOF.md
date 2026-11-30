# OEIS A340896: a Lean 4 proof of the conjecture

## 1. The conjecture

OEIS [A340896](https://oeis.org/A340896) (J. Lowell, Jan 25 2021) is the irregular triangle whose
n-th row is *"all multiples of n that have fewer than twice as many divisors as n"*. Its
COMMENTS section says:

> Conjecture: row n includes n^2 if and only if n is a power of a prime number (A000961).

Since n² is always a multiple of n, "row n includes n²" means exactly τ(n²) < 2·τ(n), where τ is
the number of divisors. So the conjecture says:

> For n ≥ 1: τ(n²) < 2·τ(n) ⟺ n is a prime power (A000961, which **includes 1**).

The OEIS page I read on 2026-11-29 still calls this a conjecture. The argument below is
elementary and may already be folklore. I did not search the literature beyond the OEIS page.

## 2. The Lean statement

```lean
theorem a340896 (n : ℕ) (hn : 0 < n) :
    (n ^ 2).divisors.card < 2 * n.divisors.card ↔ n = 1 ∨ IsPrimePow n
```

* τ is written as `Nat.divisors.card`, Mathlib's divisor-count. No other form of τ is used, so no
  conversion lemma is needed.
* Mathlib's `IsPrimePow n` means `∃ p k, Prime p ∧ 0 < k ∧ p ^ k = n`, so it leaves out 1.
  A000961 includes 1, and the left side holds at n = 1 (τ(1) = 1 < 2). The `n = 1 ∨` disjunct
  fixes this mismatch. With it, the right side means exactly "n is in A000961".
* The Lean statement does not formalize the triangle. It formalizes the τ-condition from §1,
  which is the triangle's membership test applied to the multiple n².

## 3. Mathematical proof

Let S be the set of prime factors of n and let e_p ≥ 1 be the exponent of p ∈ S. Then

  τ(n) = ∏_{p∈S} (e_p + 1),  τ(n²) = ∏_{p∈S} (2e_p + 1).

**Right side.** For n ≥ 1, "n = 1 or n is a prime power" holds exactly when |S| ≤ 1:
|S| = 0 ⟺ n = 1, and |S| = 1 ⟺ n is a prime power.

**Left side.** Split on |S|:

* **|S| = 0** (n = 1): both products are empty, and 1 < 2·1.
* **|S| = 1** (n = p^e): 2e + 1 < 2(e + 1).
* **|S| = k ≥ 2**: for each p, 3(e_p + 1) ≤ 2(2e_p + 1), which is the same as e_p ≥ 1. Taking
  the product over S gives 3^k·τ(n) ≤ 2^k·τ(n²). For k ≥ 2 we have 2·2^k < 3^k
  (write k = j + 2: 8·2^j < 9·3^j). Hence 2^k·(2τ(n)) < 3^k·τ(n) ≤ 2^k·τ(n²), so
  2τ(n) < τ(n²). In particular τ(n²) < 2τ(n) fails.

So both sides are equivalent to |S| ≤ 1. ∎

The proof uses only integer arithmetic. The ratio bound (2e+1)/(e+1) ≥ 3/2 appears as
3(e+1) ≤ 2(2e+1).

## 4. Which Lean lemmas carry each step

All lemmas live in `A340896.lean`, in namespace `A340896`.

| Step | Lemma in the file | Mathlib facts used |
|---|---|---|
| τ(n) = ∏ (e_p + 1) | used directly | `Nat.card_divisors` |
| τ(n²) = ∏ (2e_p + 1) | `card_divisors_sq` | `Nat.card_divisors`, `Nat.primeFactors_pow`, `Nat.factorization_pow` |
| e_p ≥ 1 for p ∈ S | `one_le_factorization` | `Nat.mem_primeFactors`, `Nat.Prime.factorization_pos_of_dvd` |
| 2·2^k < 3^k for k ≥ 2 | `two_mul_two_pow_lt_three_pow` | `Nat.pow_le_pow_left`, `omega` |
| \|S\| ≥ 2 ⇒ 2τ(n) < τ(n²) | `two_mul_prod_lt` (any index set, any exponents ≥ 1) | `Finset.prod_le_prod`, `Finset.prod_mul_distrib`, `Finset.prod_const`, `Finset.prod_pos`, `Nat.lt_of_mul_lt_mul_left` |
| n = 1 ∨ IsPrimePow n ⟺ \|S\| ≤ 1 | `one_or_isPrimePow_iff` | `isPrimePow_iff_card_primeFactors_eq_one`, `Finset.card_eq_zero`, `Nat.primeFactors_eq_empty` |
| Cases \|S\| = 0 and \|S\| = 1 | inside `a340896` | `Nat.le_one_iff_eq_zero_or_eq_one`, `Finset.card_eq_one`, `Finset.prod_singleton`, `omega` |

## 5. What was checked

* Toolchain `leanprover/lean4:v4.33.1`. Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`,
  the revision that google-deepmind/formal-conjectures pins.
* `lake build --wfail` succeeded with no warnings (`logs/build.log`).
* `#print axioms a340896` lists only `[propext, Classical.choice, Quot.sound]`
  (`logs/axioms.log`, from `scripts/Axioms.lean`, and again at the end of `A340896.lean`).
* The source contains no `sorry`, `admit`, `native_decide`, or added `axiom`.
* As a separate sanity check (not part of the proof), a short Python script compared both sides
  for every n ≤ 5000 and found no disagreement.
