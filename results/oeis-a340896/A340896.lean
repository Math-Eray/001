/-
OEIS A340896 (J. Lowell, 2021), arithmetic form of the conjecture:

  for n ≥ 1, τ(n²) < 2·τ(n)  ↔  n is a prime power (A000961, which includes 1).

Mathlib's `IsPrimePow` excludes 1, hence the `n = 1 ∨` disjunct.

Proof idea. Let S be the set of prime factors of n and e_p the exponent of p.
Then τ(n) = ∏_{p∈S} (e_p + 1) and τ(n²) = ∏_{p∈S} (2 e_p + 1).
* |S| = 0 (n = 1): both products are 1, and 1 < 2.
* |S| = 1 (n = p^e): 2e + 1 < 2(e + 1).
* |S| ≥ 2: from 3(e_p + 1) ≤ 2(2e_p + 1) (i.e. e_p ≥ 1) we get
  3^|S| τ(n) ≤ 2^|S| τ(n²), and 2·2^|S| < 3^|S|, so 2τ(n) < τ(n²).
On the other side, `n = 1 ∨ IsPrimePow n` holds exactly when |S| ≤ 1.
-/
import Mathlib

namespace A340896

open Finset

/-- `τ(n²) = ∏_{p ∣ n} (2·e_p + 1)`. -/
theorem card_divisors_sq {n : ℕ} (hn : n ≠ 0) :
    (n ^ 2).divisors.card = ∏ p ∈ n.primeFactors, (2 * n.factorization p + 1) := by
  rw [Nat.card_divisors (pow_ne_zero 2 hn), Nat.primeFactors_pow n two_ne_zero,
    Nat.factorization_pow]
  simp

/-- Every prime factor of `n` occurs with exponent at least 1. -/
theorem one_le_factorization {n p : ℕ} (hp : p ∈ n.primeFactors) :
    1 ≤ n.factorization p := by
  rw [Nat.mem_primeFactors] at hp
  exact hp.1.factorization_pos_of_dvd hp.2.2 hp.2.1

/-- `2 · 2^k < 3^k` for `k ≥ 2`. -/
theorem two_mul_two_pow_lt_three_pow {k : ℕ} (hk : 2 ≤ k) : 2 * 2 ^ k < 3 ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have h3 : 0 < 3 ^ j := by positivity
  rw [pow_add, pow_add]
  omega

/-- The product inequality for at least two factors, each with exponent `≥ 1`. -/
theorem two_mul_prod_lt {ι : Type*} (S : Finset ι) (e : ι → ℕ) (hS : 2 ≤ S.card)
    (he : ∀ p ∈ S, 1 ≤ e p) :
    2 * ∏ p ∈ S, (e p + 1) < ∏ p ∈ S, (2 * e p + 1) := by
  -- termwise: 3(e+1) ≤ 2(2e+1)
  have h1 : ∏ p ∈ S, (3 * (e p + 1)) ≤ ∏ p ∈ S, (2 * (2 * e p + 1)) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := he p hp; omega)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.prod_const] at h1
  -- h1 : 3^|S| * τ(n) ≤ 2^|S| * τ(n²)
  have hA : 0 < ∏ p ∈ S, (e p + 1) := Finset.prod_pos (fun _ _ => Nat.succ_pos _)
  have hpow := two_mul_two_pow_lt_three_pow hS
  have h2 : 2 ^ S.card * (2 * ∏ p ∈ S, (e p + 1)) < 2 ^ S.card * ∏ p ∈ S, (2 * e p + 1) :=
    calc 2 ^ S.card * (2 * ∏ p ∈ S, (e p + 1))
        = (2 * 2 ^ S.card) * ∏ p ∈ S, (e p + 1) := by ring
      _ < 3 ^ S.card * ∏ p ∈ S, (e p + 1) := Nat.mul_lt_mul_of_pos_right hpow hA
      _ ≤ 2 ^ S.card * ∏ p ∈ S, (2 * e p + 1) := h1
  exact Nat.lt_of_mul_lt_mul_left h2

/-- For `n ≠ 0`: `n` is 1 or a prime power iff it has at most one prime factor. -/
theorem one_or_isPrimePow_iff {n : ℕ} (hn : n ≠ 0) :
    n = 1 ∨ IsPrimePow n ↔ n.primeFactors.card ≤ 1 := by
  rw [isPrimePow_iff_card_primeFactors_eq_one]
  have h0 : n.primeFactors.card = 0 ↔ n = 1 := by
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty]
    simp [hn]
  omega

end A340896

open A340896 in
/-- **OEIS A340896 conjecture.** For `n ≥ 1`, `τ(n²) < 2·τ(n)` iff `n` is a prime power
in the sense of A000961 (which includes `1`). -/
theorem a340896 (n : ℕ) (hn : 0 < n) :
    (n ^ 2).divisors.card < 2 * n.divisors.card ↔ n = 1 ∨ IsPrimePow n := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [card_divisors_sq hn0, Nat.card_divisors hn0, one_or_isPrimePow_iff hn0]
  constructor
  · -- at least two prime factors would force `2τ(n) < τ(n²)`
    intro h
    by_contra hk
    exact absurd h (not_lt.mpr
      (two_mul_prod_lt _ _ (by omega) (fun p hp => one_le_factorization hp)).le)
  · intro hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with h0 | h1
    · -- n = 1: empty products
      rw [Finset.card_eq_zero.mp h0]
      simp
    · -- n = p^e: 2e + 1 < 2(e + 1)
      obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
      rw [hp, Finset.prod_singleton, Finset.prod_singleton]
      omega

#print axioms a340896
