import MathProof.A063880Even3

/-!
# Adapter: Left-to-Solve `unique_primitive_108.R1.H1` and `R1.H1.R1.H1` from the repo's
three-prime theorem

This file contains **no new mathematics**: it bridges the repo theorem
`eq_108_of_card_primeFactors_le_three` to the statements of two open external steps.

* `IsPrimitiveTerm'` mirrors upstream `OeisA63880.IsPrimitiveTerm` =
  `{n | A n}.IsPrimitive n`, where upstream (FormalConjecturesForMathlib/NumberTheory/Primitive.lean)
  `Set.IsPrimitive S n := n ∈ S ∧ Disjoint (n.properDivisors : Set ℕ) S`.
* `A`, `usigma`, `unitaryDivisors` in this repo are textually identical to upstream.
-/

namespace OeisA63880

open scoped ArithmeticFunction.sigma

/-- Verbatim mirror of upstream `Set.IsPrimitive`. -/
def SetIsPrimitive (S : Set ℕ) (n : ℕ) : Prop :=
  n ∈ S ∧ Disjoint (n.properDivisors : Set ℕ) S

/-- Mirror of upstream `IsPrimitiveTerm`. -/
abbrev IsPrimitiveTerm' (n : ℕ) : Prop := SetIsPrimitive {n | A n} n

theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow hp (i := 1)
  simp [Finset.sum_range_succ] at this
  omega

/-- Removing a prime that divides `m * p` exactly once preserves membership. -/
theorem A_of_mul_prime' {m p : ℕ} (hm : 0 < m) (hA : A (m * p)) (hp : p.Prime)
    (hpm : ¬ p ∣ m) : A m := by
  refine ⟨hm, ?_⟩
  have hcop : m.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm).symm
  have h := hA.2
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, usigma_mul hcop,
    sigma_one_prime hp, show usigma p = 1 + p by simpa using usigma_prime_pow hp one_pos] at h
  have hp1 : 0 < p + 1 := by omega
  have : σ 1 m * (p + 1) = (2 * usigma m) * (p + 1) := by rw [h]; ring
  exact Nat.eq_of_mul_eq_mul_right hp1 this

/-- Primitive terms are powerful (mirror of upstream `powerful_of_isPrimitiveTerm`), stated with
the exponent form used by the repo. -/
theorem two_le_factorization_of_primitive {n : ℕ} (h : IsPrimitiveTerm' n) :
    ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hn : 0 < n := h.1.1
  by_contra hlt
  push Not at hlt
  have hp2 : ¬ p ^ 2 ∣ n := by
    rw [hpp.pow_dvd_iff_le_factorization hn.ne']; omega
  obtain ⟨m, rfl⟩ := hpn
  have hm : 0 < m := Nat.pos_of_mul_pos_left hn
  have hpm : ¬ p ∣ m := fun hd => hp2 (by rw [sq]; exact Nat.mul_dvd_mul_left p hd)
  have hAm : A m := A_of_mul_prime' hm (by rw [mul_comm]; exact h.1) hpp hpm
  have hlt' : m < p * m := by have := hpp.two_le; nlinarith
  have hmem : m ∈ ((p * m).properDivisors : Set ℕ) := by
    simp only [Finset.mem_coe, Nat.mem_properDivisors]
    exact ⟨dvd_mul_left m p, hlt'⟩
  exact Set.disjoint_left.1 h.2 hmem hAm

theorem primeFactors_108 : Nat.primeFactors 108 = {2, 3} := by
  rw [show (108:ℕ) = 2 ^ 2 * 3 ^ 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_two,
    Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  ext x; simp

/-- **External step `unique_primitive_108.R1.H1`.** No primitive term has exactly three prime
factors. (Reuses `eq_108_of_card_primeFactors_le_three`; `108 = 2²·3³` has two.) -/
theorem H1_no_primitive_three : ∀ n : ℕ, n.primeFactors.card = 3 → ¬ IsPrimitiveTerm' n := by
  intro n hcard hprim
  have h108 := eq_108_of_card_primeFactors_le_three hprim.1
    (two_le_factorization_of_primitive hprim) hcard.le
  subst h108
  rw [primeFactors_108] at hcard
  simp at hcard

/-- **External step `unique_primitive_108.R1.H1.R1.H1`** (statement as displayed on the
Left-to-Solve page). -/
theorem H1_R1_H1 : ∀ a b c q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q < r → 2 ≤ a → 3 ≤ b →
    3 ≤ c → Odd b → Odd c →
    σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (r ^ c) ≠ 2 * ((2 ^ a + 1) * (q ^ b + 1) * (r ^ c + 1)) := by
  intro a b c q r hq hr hq5 hqr ha hb hc _ _ heq
  have h2q : Nat.Coprime (2 ^ a) (q ^ b) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hq).2 (by omega))
  have h2r : Nat.Coprime (2 ^ a) (r ^ c) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes Nat.prime_two hr).2 (by omega))
  have hqr' : Nat.Coprime (q ^ b) (r ^ c) :=
    Nat.Coprime.pow _ _ ((Nat.coprime_primes hq hr).2 (by omega))
  have hc1 : Nat.Coprime (2 ^ a * q ^ b) (r ^ c) := Nat.coprime_mul_iff_left.2 ⟨h2r, hqr'⟩
  have h2a : 2 ^ a ≠ 0 := by positivity
  have hqb : q ^ b ≠ 0 := (pow_pos hq.pos _).ne'
  have hrc : r ^ c ≠ 0 := (pow_pos hr.pos _).ne'
  have h2aqb : 2 ^ a * q ^ b ≠ 0 := mul_ne_zero h2a hqb
  set n := 2 ^ a * q ^ b * r ^ c with hn
  have hnpos : 0 < n := Nat.pos_of_ne_zero (mul_ne_zero h2aqb hrc)
  have hA : A n := by
    refine ⟨hnpos, ?_⟩
    rw [hn, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h2q, usigma_mul hc1,
      usigma_mul h2q, usigma_prime_pow Nat.prime_two (by omega), usigma_prime_pow hq (by omega),
      usigma_prime_pow hr (by omega)]
    rw [heq]; ring
  have hfac2 : n.factorization 2 = a := by
    rw [hn, Nat.factorization_mul h2aqb hrc,
      Nat.factorization_mul h2a hqb]
    simp [Nat.Prime.factorization_pow, Nat.prime_two.factorization, hq.factorization,
      hr.factorization, Finsupp.single_apply, show q ≠ 2 by omega, show r ≠ 2 by omega,
      show (2:ℕ) ≠ q by omega, show (2:ℕ) ≠ r by omega]
  have hfacq : n.factorization q = b := by
    rw [hn, Nat.factorization_mul h2aqb hrc,
      Nat.factorization_mul h2a hqb]
    simp [Nat.Prime.factorization_pow, Nat.prime_two.factorization, hq.factorization,
      hr.factorization, Finsupp.single_apply, show q ≠ 2 by omega, show r ≠ q by omega,
      show q ≠ r by omega]
  have hfacr : n.factorization r = c := by
    rw [hn, Nat.factorization_mul h2aqb hrc,
      Nat.factorization_mul h2a hqb]
    simp [Nat.Prime.factorization_pow, Nat.prime_two.factorization, hq.factorization,
      hr.factorization, Finsupp.single_apply, show r ≠ 2 by omega, show r ≠ q by omega,
      show q ≠ r by omega]
  have hpf : n.primeFactors = {2, q, r} := by
    rw [hn, Nat.primeFactors_mul h2aqb hrc,
      Nat.primeFactors_mul h2a hqb,
      Nat.primeFactors_prime_pow (by omega) Nat.prime_two,
      Nat.primeFactors_prime_pow (by omega) hq, Nat.primeFactors_prime_pow (by omega) hr]
    ext x; simp [or_assoc]
  have hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p := by
    rw [hpf]; intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · rw [hfac2]; exact ha
    · rw [hfacq]; omega
    · rw [hfacr]; omega
  have hcard : n.primeFactors.card ≤ 3 := by
    rw [hpf]; exact Finset.card_le_three
  have h108 := eq_108_of_card_primeFactors_le_three hA hpow hcard
  have hqd : q ∣ n := by
    rw [hn]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _) _
  rw [h108] at hqd
  have hq108 : q ∈ Nat.primeFactors 108 := Nat.mem_primeFactors.2 ⟨hq, hqd, by norm_num⟩
  rw [primeFactors_108] at hq108
  simp at hq108
  omega

end OeisA63880
