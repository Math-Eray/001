import MathProof.A063880InfF1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A063880: Uniform-in-K Impossibility for `|F| = 2` Solutions at Infinity (T = 100/91)

This file formalizes a new elementary method for bounding monotone Euler products and
eliminating infinite families of `|F| = 2` solutions at infinity uniformly across all
2-adic classes `K ≥ 1`:

1. **Universal Monotone Euler-Product Bound (`abstract_theorem_U`, `abstract_theorem_U_init`)**:
   Using a dyadic pigeonhole induction (`w_s = 2^{-(s+1)}`), we eliminate all `m`-dependence
   from the double-exponential base, achieving the exact universal constant `c_U = 8`.
2. **Skipped-Term Universal Bound (`abstract_theorem_U_skip`)**:
   A `q`-skipping induction yielding the exact universal constant `c_skip = 16`, which saves
   a full factor of `2` in the double exponent when combined with Lemma NM.
3. **Near-Miss Lemma (`lemma_NM`)**:
   For distinct primes `q, s`, `f ≥ 2`, and positive naturals `A, B` with
   `r(q, f) * s / (s - 1) = A / B`, we have `q ^ (f - 2) < 3 * A * B`.
4. **Two-Stage Nested Crossing-Index + Multi-Step NM (`stage2_NM_r`)** and
   **Master Exponent Bound (`inf_F2_100_91_exp_bound`)**:
   Any `|F| = 2` solution at infinity for `T = 100/91` satisfies `e < 16 * 2^|S| - 1` and
   `f < 16 * 2^|S| - 1`.
5. **Uniform-in-K Corollaries**:
   * `no_inf_F2_100_91_even_odd`: No even-odd `|F| = 2` solution at infinity for `T = 100/91`
     exists in ANY 2-adic class `(-1, K + 3)` (`K = 1, 2, 3, ...`, all `|S| ≥ 1`).
   * `no_inf_F2_100_91_of_two_adic_dvd`: No `|F| = 2` solution exists whenever
     `2 ^ (S.card + 4) ∣ (f + 1)` (covering all 2-adic excess classes `|S| ≤ max(α, β) - 3`).
-/

namespace OeisA63880

open scoped ArithmeticFunction.sigma BigOperators

/-! ## Section 1: Elementary `ℕ` exponential-vs-quadratic inequalities -/

private lemma nat_pow2_ge_sq_3 (m : ℕ) (hm : 2 ≤ m) : m * m ≤ 3 * 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : k - 1 + 1 = k := by omega
    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]
    rcases (by omega : k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | hk4
    · norm_num
    · norm_num
    · have : 2 * k + 1 ≤ k * k := by nlinarith
      nlinarith

private lemma nat_pow2_sub_ge_2sq (s : ℕ) (hs : 1 ≤ s) : 2 * s * s ≤ 3 * (2 ^ s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k) with rfl | rfl | rfl | hk4
    · norm_num
    · norm_num
    · norm_num
    · have hsq : 2 * (2 * k + 1) + 3 ≤ 2 * k * k := by nlinarith
      have hmul : 2 * (k + 1) * (k + 1) = 2 * k * k + 2 * (2 * k + 1) := by ring
      omega

private lemma nat_pow2_ge_prod_pred (m : ℕ) (hm : 3 ≤ m) : m * (m - 1) ≤ 3 * 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ]
    rcases (by omega : k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | hk5
    · norm_num
    · norm_num
    · have hk1 : k + 1 - 1 = k := by omega
      rw [hk1]
      have hmul : (k + 1) * k = k * (k - 1) + 2 * k := by
        zify [show 1 ≤ k by omega]; ring
      have h2k : 2 * k ≤ k * (k - 1) := by
        zify [show 1 ≤ k by omega]; nlinarith
      omega

private lemma nat_pow2_4_ge_sq (s : ℕ) (hs : 1 ≤ s) : s * s ≤ 4 * 2 ^ (s - 1) := by
  rcases (by omega : s = 1 ∨ 2 ≤ s) with rfl | hs2
  · norm_num
  · have := nat_pow2_ge_sq_3 s hs2; omega

private lemma nat_pow2_4_ge_3_add (s : ℕ) (hs : 1 ≤ s) :
    3 + 2 * s * (s - 1) ≤ 4 * 2 ^ (s - 1) := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 5 ≤ k) with rfl | rfl | rfl | rfl | hk5
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · have hk1 : k - 1 + 1 = k := by omega
      rw [hk1]
      have hmul : 2 * (k + 1) * k = 2 * k * (k - 1) + 4 * k := by
        zify [show 1 ≤ k by omega]; ring
      have h4k : 4 * k + 3 ≤ 2 * k * (k - 1) := by
        zify [show 1 ≤ k by omega]; nlinarith
      omega

private lemma nat_pow2_4_ge_m_sub2 (m : ℕ) (hm : 4 ≤ m) :
    m * (m - 2) ≤ 4 * 2 ^ (m - 3) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [show k + 1 - 3 = k - 3 + 1 by omega, pow_succ]
    rcases (by omega : k = 4 ∨ k = 5 ∨ 6 ≤ k) with rfl | rfl | hk6
    · norm_num
    · norm_num
    · have hk2 : k + 1 - 2 = k - 1 := by omega
      rw [hk2]
      have hmul : (k + 1) * (k - 1) = k * (k - 2) + (2 * k - 1) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ 2 * k by omega]; ring
      have h2k : 2 * k - 1 ≤ k * (k - 2) := by
        zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 1 ≤ 2 * k by omega]; nlinarith
      omega

private lemma nat_2pow_ge_2mul (s : ℕ) (hs : 1 ≤ s) : 2 * s ≤ 2 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

private lemma nat_2pow_sub2_ge_m (m : ℕ) (hm : 4 ≤ m) : m ≤ 2 ^ (m - 2) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [show k + 1 - 2 = k - 2 + 1 by omega, pow_succ]; omega

private lemma nat_m_le_2pow_sub1 (m : ℕ) (hm : 2 ≤ m) : m ≤ 2 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [show k + 1 - 1 = k - 1 + 1 by omega, pow_succ]; omega

private lemma nat_m_sub1_le_2pow_sub2 (m : ℕ) (hm : 3 ≤ m) : m - 1 ≤ 2 ^ (m - 2) := by
  have := nat_m_le_2pow_sub1 (m - 1) (by omega)
  simpa [show m - 1 - 1 = m - 2 by omega] using this

/-! ## Section 2: Dyadic Pigeonhole & Universal Monotone Bounds (`Theorem U`, `Theorem U-skip`) -/

private lemma sum_dyadic_lt_one (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 : ℝ) / 2 ^ (i + 1)) < 1 := by
  have h : ∑ i ∈ Finset.range m, ((1 : ℝ) / 2 ^ (i + 1)) = 1 - 1 / (2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  rw [h]
  have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
  linarith

/-- **Dyadic Pigeonhole Lemma**: if `∑_{i < m} y i > R0 > 0`, then some `s < m` has
`y s ≥ R0 / 2^(s + 1)`. -/
lemma dyadic_pigeonhole {m : ℕ} {y : ℕ → ℝ} {R0 : ℝ}
    (hR0 : 0 < R0) (hsum : R0 < ∑ i ∈ Finset.range m, y i) :
    ∃ s < m, R0 / (2 : ℝ) ^ (s + 1) ≤ y s := by
  by_contra hall
  push Not at hall
  have hle : ∑ i ∈ Finset.range m, y i ≤ ∑ i ∈ Finset.range m, (R0 / (2 : ℝ) ^ (i + 1)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact (hall i (Finset.mem_range.1 hi)).le
  have hfac : ∑ i ∈ Finset.range m, (R0 / (2 : ℝ) ^ (i + 1)) =
      R0 * ∑ i ∈ Finset.range m, ((1 : ℝ) / 2 ^ (i + 1)) := by
    rw [Finset.mul_sum]; congr 1; ext i; ring
  have hlt : R0 * ∑ i ∈ Finset.range m, ((1 : ℝ) / 2 ^ (i + 1)) < R0 * 1 :=
    mul_lt_mul_of_pos_left (sum_dyadic_lt_one m) hR0
  linarith

private lemma prod_ge_pow_of_antitone {s : ℕ} {y : ℕ → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hanti : ∀ i j, i ≤ j → j < s → y j ≤ y i)
    (hlast : 0 < s → c ≤ y (s - 1)) :
    c ^ s ≤ ∏ i ∈ Finset.range s, y i := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  · calc c ^ s = ∏ _i ∈ Finset.range s, c := by simp
      _ ≤ ∏ i ∈ Finset.range s, y i := by
        apply Finset.prod_le_prod (fun _ _ => hc)
        intro i hi
        have hi' : i ≤ s - 1 := by
          have := Finset.mem_range.1 hi; omega
        exact (hlast hs).trans (hanti i (s - 1) hi' (by omega))

private lemma prod_lt_one {s : ℕ} {y : ℕ → ℝ} (hs : 0 < s)
    (hy0 : ∀ i < s, 0 < y i) (hy1 : ∀ i < s, y i < 1) :
    ∏ i ∈ Finset.range s, y i < 1 := by
  rcases Nat.exists_eq_succ_of_ne_zero hs.ne' with ⟨k, rfl⟩
  rw [Finset.prod_range_succ]
  have h1 : ∏ i ∈ Finset.range k, y i ≤ 1 := by
    calc ∏ i ∈ Finset.range k, y i ≤ ∏ _i ∈ Finset.range k, (1 : ℝ) :=
          Finset.prod_le_prod (fun i hi => (hy0 i (by have := Finset.mem_range.1 hi; omega)).le)
            (fun i hi => (hy1 i (by have := Finset.mem_range.1 hi; omega)).le)
      _ = 1 := by simp
  have hp : 0 < ∏ i ∈ Finset.range k, y i :=
    Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
  have hlast := hy1 k (by omega)
  nlinarith

/-- Helper: `c_U = 8` induction step inequality for `s ≥ 1` (1-indexed):
`((R0 / 2^s)^s)^2 / (8 * A^2) ≥ (R0 / (8 * A))^(2^s)`. -/
private lemma step_ineq_U {s : ℕ} (hs : 1 ≤ s) {A R0 : ℝ}
    (hA : 1 ≤ A) (hR0 : 0 < R0) (hRA : R0 ≤ A) :
    (R0 / (8 * A)) ^ (2 ^ s) ≤ ((R0 / (2 : ℝ) ^ s) ^ s) ^ 2 / (8 * A ^ 2) := by
  have hApos : (0 : ℝ) < A := by linarith
  have h1 : ((R0 / (2 : ℝ) ^ s) ^ s) ^ 2 / (8 * A ^ 2) =
      R0 ^ (2 * s) / ((2 : ℝ) ^ (2 * s * s) * 8 * A ^ 2) := by
    rw [div_pow, div_pow, div_div, ← pow_mul, ← pow_mul, ← pow_mul]
    have h2s : s * 2 = 2 * s := by ring
    have h2ss : s * (2 * s) = 2 * s * s := by ring
    rw [h2s, h2ss]
    ring
  rw [h1, div_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have hexp_2s : 2 * s ≤ 2 ^ s := nat_2pow_ge_2mul s hs
  have hexp_2 : 2 ≤ 2 ^ s := by
    calc 2 = 2 * 1 := by norm_num
      _ ≤ 2 * s := by omega
      _ ≤ 2 ^ s := hexp_2s
  have hR_pow : R0 ^ (2 ^ s) = R0 ^ (2 * s) * R0 ^ (2 ^ s - 2 * s) := by
    rw [← pow_add, Nat.add_sub_cancel' hexp_2s]
  have hA_pow : A ^ (2 ^ s) = A ^ 2 * A ^ (2 ^ s - 2) := by
    rw [← pow_add, Nat.add_sub_cancel' hexp_2]
  have h8_pow : (8 : ℝ) ^ (2 ^ s) = 8 * (8 : ℝ) ^ (2 ^ s - 1) := by
    have h1s : 1 ≤ 2 ^ s := by omega
    rw [← pow_succ', Nat.sub_add_cancel h1s]
  have hRA_pow : R0 ^ (2 ^ s - 2 * s) ≤ A ^ (2 ^ s - 2) := by
    calc R0 ^ (2 ^ s - 2 * s) ≤ A ^ (2 ^ s - 2 * s) := pow_le_pow_left₀ hR0.le hRA _
      _ ≤ A ^ (2 ^ s - 2) := pow_le_pow_right₀ hA (by omega)
  have h28 : (2 : ℝ) ^ (2 * s * s) ≤ (8 : ℝ) ^ (2 ^ s - 1) := by
    calc (2 : ℝ) ^ (2 * s * s) ≤ (2 : ℝ) ^ (3 * (2 ^ s - 1)) :=
          pow_le_pow_right₀ (by norm_num) (nat_pow2_sub_ge_2sq s hs)
      _ = ((2 : ℝ) ^ 3) ^ (2 ^ s - 1) := by rw [pow_mul]
      _ = (8 : ℝ) ^ (2 ^ s - 1) := by norm_num
  rw [hR_pow, hA_pow, h8_pow]
  have hR0_2s : 0 ≤ R0 ^ (2 * s) := by positivity
  have hA2 : 0 ≤ A ^ 2 := by positivity
  calc R0 ^ (2 * s) * R0 ^ (2 ^ s - 2 * s) * ((2 : ℝ) ^ (2 * s * s) * 8 * A ^ 2)
      = R0 ^ (2 * s) * (8 * A ^ 2) * (R0 ^ (2 ^ s - 2 * s) * (2 : ℝ) ^ (2 * s * s)) := by ring
    _ ≤ R0 ^ (2 * s) * (8 * A ^ 2) * (A ^ (2 ^ s - 2) * (8 : ℝ) ^ (2 ^ s - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hRA_pow h28 (by positivity) (by positivity)
    _ = R0 ^ (2 * s) * (8 * (8 : ℝ) ^ (2 ^ s - 1) * (A ^ 2 * A ^ (2 ^ s - 2))) := by ring

/-- **Abstract Theorem U (Full Product, `c_U = 8`)**:
For any `m ≥ 1`, `A ≥ 1`, `0 < R0 ≤ A`, and decreasing `y 0 ≥ y 1 ≥ ... ≥ y (m-1) > 0`
with `y i < 1`, partial remainders `R j = R0 - ∑_{i < j} y i > 0`, `∑_{i < m} y i > R0`,
and Liouville condition `R j ≥ (∏_{i < j} y i) / A` for `1 ≤ j < m`, we have
`∏_{i < m} y i ≥ A * (R0 / (8 * A)) ^ (2 ^ (m - 1))`. -/
theorem abstract_theorem_U : ∀ m : ℕ, 1 ≤ m →
    ∀ (y : ℕ → ℝ) (A R0 : ℝ),
      1 ≤ A → 0 < R0 → R0 ≤ A →
      (∀ i < m, 0 < y i) → (∀ i < m, y i < 1) →
      (∀ i j, i ≤ j → j < m → y j ≤ y i) →
      (R0 < ∑ i ∈ Finset.range m, y i) →
      (∀ j, 1 ≤ j → j < m → (∏ i ∈ Finset.range j, y i) / A ≤ R0 - ∑ i ∈ Finset.range j, y i) →
      A * (R0 / (8 * A)) ^ (2 ^ (m - 1)) ≤ ∏ i ∈ Finset.range m, y i := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm y A R0 hA hR0 hRA hy0 hy1 hanti hsum hliouv
    have hApos : (0 : ℝ) < A := by linarith
    rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
    · -- Base case m = 1
      simp only [Nat.sub_self, pow_zero, pow_one, Finset.range_one, Finset.prod_singleton,
        Finset.sum_singleton] at hsum ⊢
      have : A * (R0 / (8 * A)) = R0 / 8 := by field_simp
      rw [this]; linarith
    · -- Induction step m ≥ 2
      obtain ⟨s0, hs0_lt, hs0_ge⟩ := dyadic_pigeonhole hR0 hsum
      set s := s0 + 1 with hs_def
      have hs1 : 1 ≤ s := by omega
      have hsm : s ≤ m := by omega
      have hYs_ge : (R0 / (2 : ℝ) ^ s) ^ s ≤ ∏ i ∈ Finset.range s, y i :=
        prod_ge_pow_of_antitone (by positivity)
          (fun i j hij hjs => hanti i j hij (by omega))
          (fun _ => by simpa [hs_def] using hs0_ge)
      rcases (by omega : s = m ∨ s < m) with hsm_eq | hs_lt
      · -- Subcase s = m
        rw [hsm_eq] at hYs_ge
        refine le_trans ?_ hYs_ge
        rw [div_pow, div_pow, mul_pow]
        have hm_pow : m ≤ 2 ^ (m - 1) := nat_m_le_2pow_sub1 m hm2
        have h1m : 1 ≤ 2 ^ (m - 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have hR_split : R0 ^ (2 ^ (m - 1)) = R0 ^ m * R0 ^ (2 ^ (m - 1) - m) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_pow]
        have hA_split : A ^ (2 ^ (m - 1)) = A * A ^ (2 ^ (m - 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1m]
        have hRA_pow : R0 ^ (2 ^ (m - 1) - m) ≤ A ^ (2 ^ (m - 1) - 1) := by
          calc R0 ^ (2 ^ (m - 1) - m) ≤ A ^ (2 ^ (m - 1) - m) := pow_le_pow_left₀ hR0.le hRA _
            _ ≤ A ^ (2 ^ (m - 1) - 1) := pow_le_pow_right₀ hA (by omega)
        have h28 : (2 : ℝ) ^ (m * m) ≤ (8 : ℝ) ^ (2 ^ (m - 1)) := by
          calc (2 : ℝ) ^ (m * m) ≤ (2 : ℝ) ^ (3 * 2 ^ (m - 1)) :=
                pow_le_pow_right₀ (by norm_num) (nat_pow2_ge_sq_3 m hm2)
            _ = ((2 : ℝ) ^ 3) ^ (2 ^ (m - 1)) := by rw [pow_mul]
            _ = (8 : ℝ) ^ (2 ^ (m - 1)) := by norm_num
        rw [hR_split, hA_split, ← pow_mul]
        calc A * (R0 ^ m * R0 ^ (2 ^ (m - 1) - m)) * (2 : ℝ) ^ (m * m)
            = A * R0 ^ m * (R0 ^ (2 ^ (m - 1) - m) * (2 : ℝ) ^ (m * m)) := by ring
          _ ≤ A * R0 ^ m * (A ^ (2 ^ (m - 1) - 1) * (8 : ℝ) ^ (2 ^ (m - 1))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul hRA_pow h28 (by positivity) (by positivity)
          _ = R0 ^ m * ((8 : ℝ) ^ (2 ^ (m - 1)) * (A * A ^ (2 ^ (m - 1) - 1))) := by ring
      · -- Subcase 1 ≤ s < m: apply IH to shifted sequence y' i = y (s + i) of length m - s
        set Ys := ∏ i ∈ Finset.range s, y i
        set Rs := R0 - ∑ i ∈ Finset.range s, y i
        have hYs_pos : 0 < Ys := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
        have hYs_lt1 : Ys < 1 := prod_lt_one hs1 (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
        have hRs_ge : Ys / A ≤ Rs := hliouv s hs1 hs_lt
        have hRs_pos : 0 < Rs := lt_of_lt_of_le (by positivity) hRs_ge
        have hRs_lt : Rs < R0 := by
          have hsp : 0 < ∑ i ∈ Finset.range s, y i :=
            Finset.sum_pos (fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega))
              (Finset.nonempty_range_iff.2 (by omega))
          linarith
        set A' := A / Ys
        have hA'_ge : 1 ≤ A' := by
          rw [le_div_iff₀ hYs_pos]; linarith
        have hRs_le_A' : Rs ≤ A' := by
          have : A ≤ A' := by rw [le_div_iff₀ hYs_pos]; nlinarith
          linarith
        have hsum_split : ∑ i ∈ Finset.range m, y i =
            (∑ i ∈ Finset.range s, y i) + ∑ i ∈ Finset.range (m - s), y (s + i) := by
          rw [← Finset.sum_range_add, Nat.add_sub_cancel' hsm]
        have hprod_split : ∏ i ∈ Finset.range m, y i =
            Ys * ∏ i ∈ Finset.range (m - s), y (s + i) := by
          rw [← Finset.prod_range_add, Nat.add_sub_cancel' hsm]
        have hih := ih (m - s) (by omega) (by omega) (fun i => y (s + i)) A' Rs
          hA'_ge hRs_pos hRs_le_A'
          (fun i hi => hy0 (s + i) (by omega))
          (fun i hi => hy1 (s + i) (by omega))
          (fun i j hij hj => hanti (s + i) (s + j) (by omega) (by omega))
          (by linarith)
          (fun j hj1 hjlt => by
            have hlj := hliouv (s + j) (by omega) (by omega)
            rw [Finset.prod_range_add, Finset.sum_range_add] at hlj
            have h1 : (∏ i ∈ Finset.range j, y (s + i)) / A' =
                (Ys * ∏ i ∈ Finset.range j, y (s + i)) / A := by
              dsimp only [A']; field_simp
            rw [h1]
            linarith)
        rw [hprod_split]
        have hmul : Ys * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 1))) =
            A * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 1)) := by
          have h1 : Ys * A' = A := by dsimp only [A']; field_simp
          have h2 : Rs / (8 * A') = Rs * Ys / (8 * A) := by dsimp only [A']; field_simp
          rw [← mul_assoc, h1, h2]
        have hstep : (R0 / (8 * A)) ^ (2 ^ s) ≤ Rs * Ys / (8 * A) := by
          calc (R0 / (8 * A)) ^ (2 ^ s) ≤ ((R0 / (2 : ℝ) ^ s) ^ s) ^ 2 / (8 * A ^ 2) :=
                step_ineq_U hs1 hA hR0 hRA
            _ ≤ Ys ^ 2 / (8 * A ^ 2) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact pow_le_pow_left₀ (by positivity) hYs_ge 2
            _ = (Ys / A) * Ys / (8 * A) := by ring
            _ ≤ Rs * Ys / (8 * A) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hRs_ge hYs_pos.le
        have hpow_step : (R0 / (8 * A)) ^ (2 ^ (m - 1)) ≤ (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 1)) := by
          have hexp : 2 ^ s * 2 ^ (m - s - 1) = 2 ^ (m - 1) := by
            rw [← pow_add]; congr 1; omega
          rw [← hexp, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hstep _
        calc A * (R0 / (8 * A)) ^ (2 ^ (m - 1))
            ≤ A * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 1)) :=
              mul_le_mul_of_nonneg_left hpow_step hApos.le
          _ = Ys * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 1))) := hmul.symm
          _ ≤ Ys * ∏ i ∈ Finset.range (m - s), y (s + i) :=
              mul_le_mul_of_nonneg_left hih hYs_pos.le

/-- **Abstract Theorem U (Prefix of length `m - 1`, `c_U = 8`)**:
Under the same hypotheses for `m ≥ 2`, the product of the first `m - 1` terms satisfies
`∏_{i < m - 1} y i ≥ A * (R0 / (8 * A)) ^ (2 ^ (m - 2))`. -/
theorem abstract_theorem_U_init : ∀ m : ℕ, 2 ≤ m →
    ∀ (y : ℕ → ℝ) (A R0 : ℝ),
      1 ≤ A → 0 < R0 → R0 ≤ A →
      (∀ i < m, 0 < y i) → (∀ i < m, y i < 1) →
      (∀ i j, i ≤ j → j < m → y j ≤ y i) →
      (R0 < ∑ i ∈ Finset.range m, y i) →
      (∀ j, 1 ≤ j → j < m → (∏ i ∈ Finset.range j, y i) / A ≤ R0 - ∑ i ∈ Finset.range j, y i) →
      A * (R0 / (8 * A)) ^ (2 ^ (m - 2)) ≤ ∏ i ∈ Finset.range (m - 1), y i := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm y A R0 hA hR0 hRA hy0 hy1 hanti hsum hliouv
    have hApos : (0 : ℝ) < A := by linarith
    rcases (by omega : m = 2 ∨ 3 ≤ m) with rfl | hm3
    · -- Base case m = 2: y 0 + y 1 > R0 and y 1 ≤ y 0 ⇒ y 0 > R0 / 2 > R0 / 8
      simp only [Nat.sub_self, pow_zero, pow_one, show 2 - 1 = 1 by norm_num,
        Finset.range_one, Finset.prod_singleton]
      rw [Finset.sum_range_succ, Finset.sum_range_one] at hsum
      have hy10 : y 1 ≤ y 0 := hanti 0 1 (by omega) (by omega)
      have : A * (R0 / (8 * A)) = R0 / 8 := by field_simp
      rw [this]; linarith
    · -- Induction step m ≥ 3
      obtain ⟨s0, hs0_lt, hs0_ge⟩ := dyadic_pigeonhole hR0 hsum
      set s := s0 + 1 with hs_def
      have hs1 : 1 ≤ s := by omega
      have hsm : s ≤ m := by omega
      have hs_eq : s = s0 + 1 := rfl
      rcases (by omega : s = m ∨ s = m - 1 ∨ s ≤ m - 2) with hsm_eq | hsm1 | hs_le
      · -- Subcase s = m: y 0 ≥ ... ≥ y (m-2) ≥ y (m-1) ≥ R0 / 2^m
        have hYm1 : (R0 / (2 : ℝ) ^ m) ^ (m - 1) ≤ ∏ i ∈ Finset.range (m - 1), y i :=
          prod_ge_pow_of_antitone (by positivity)
            (fun i j hij hjs => hanti i j hij (by omega))
            (fun _ => by
              have hge : R0 / (2 : ℝ) ^ m ≤ y (m - 1) := by
                simpa [hsm_eq, show s0 = m - 1 by omega] using hs0_ge
              exact hge.trans (hanti (m - 1 - 1) (m - 1) (by omega) (by omega)))
        refine le_trans ?_ hYm1
        rw [div_pow, div_pow, mul_pow, mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_pow : m - 1 ≤ 2 ^ (m - 2) := nat_m_sub1_le_2pow_sub2 m hm3
        have h1m : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by norm_num)
        have hR_split : R0 ^ (2 ^ (m - 2)) = R0 ^ (m - 1) * R0 ^ (2 ^ (m - 2) - (m - 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_pow]
        have hA_split : A ^ (2 ^ (m - 2)) = A * A ^ (2 ^ (m - 2) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1m]
        have hRA_pow : R0 ^ (2 ^ (m - 2) - (m - 1)) ≤ A ^ (2 ^ (m - 2) - 1) := by
          calc R0 ^ (2 ^ (m - 2) - (m - 1)) ≤ A ^ (2 ^ (m - 2) - (m - 1)) :=
                pow_le_pow_left₀ hR0.le hRA _
            _ ≤ A ^ (2 ^ (m - 2) - 1) := pow_le_pow_right₀ hA (by omega)
        have h28 : (2 : ℝ) ^ (m * (m - 1)) ≤ (8 : ℝ) ^ (2 ^ (m - 2)) := by
          calc (2 : ℝ) ^ (m * (m - 1)) ≤ (2 : ℝ) ^ (3 * 2 ^ (m - 2)) :=
                pow_le_pow_right₀ (by norm_num) (nat_pow2_ge_prod_pred m hm3)
            _ = ((2 : ℝ) ^ 3) ^ (2 ^ (m - 2)) := by rw [pow_mul]
            _ = (8 : ℝ) ^ (2 ^ (m - 2)) := by norm_num
        rw [hR_split, hA_split, ← pow_mul]
        calc A * (R0 ^ (m - 1) * R0 ^ (2 ^ (m - 2) - (m - 1))) * (2 : ℝ) ^ (m * (m - 1))
            = A * R0 ^ (m - 1) * (R0 ^ (2 ^ (m - 2) - (m - 1)) * (2 : ℝ) ^ (m * (m - 1))) := by ring
          _ ≤ A * R0 ^ (m - 1) * (A ^ (2 ^ (m - 2) - 1) * (8 : ℝ) ^ (2 ^ (m - 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul hRA_pow h28 (by positivity) (by positivity)
          _ = R0 ^ (m - 1) * ((8 : ℝ) ^ (2 ^ (m - 2)) * (A * A ^ (2 ^ (m - 2) - 1))) := by ring
      · -- Subcase s = m - 1: stronger than s = m since 2^(m-1) ≤ 2^m!
        have hYm1 : (R0 / (2 : ℝ) ^ m) ^ (m - 1) ≤ ∏ i ∈ Finset.range (m - 1), y i := by
          have hge : R0 / (2 : ℝ) ^ m ≤ y (m - 2) := by
            have h1 : R0 / (2 : ℝ) ^ m ≤ R0 / (2 : ℝ) ^ s := by
              apply div_le_div_of_nonneg_left hR0.le (by positivity)
              exact pow_le_pow_right₀ (by norm_num) (by omega)
            exact h1.trans (by simpa [show s0 = m - 2 by omega] using hs0_ge)
          exact prod_ge_pow_of_antitone (by positivity)
            (fun i j hij hjs => hanti i j hij (by omega))
            (fun _ => by simpa [show m - 1 - 1 = m - 2 by omega] using hge)
        refine le_trans ?_ hYm1
        rw [div_pow, div_pow, mul_pow, mul_div_assoc',
          div_le_div_iff₀ (by positivity) (by positivity)]
        have hm_pow : m - 1 ≤ 2 ^ (m - 2) := nat_m_sub1_le_2pow_sub2 m hm3
        have h1m : 1 ≤ 2 ^ (m - 2) := Nat.one_le_pow _ _ (by norm_num)
        have hR_split : R0 ^ (2 ^ (m - 2)) = R0 ^ (m - 1) * R0 ^ (2 ^ (m - 2) - (m - 1)) := by
          rw [← pow_add, Nat.add_sub_cancel' hm_pow]
        have hA_split : A ^ (2 ^ (m - 2)) = A * A ^ (2 ^ (m - 2) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel h1m]
        have hRA_pow : R0 ^ (2 ^ (m - 2) - (m - 1)) ≤ A ^ (2 ^ (m - 2) - 1) := by
          calc R0 ^ (2 ^ (m - 2) - (m - 1)) ≤ A ^ (2 ^ (m - 2) - (m - 1)) :=
                pow_le_pow_left₀ hR0.le hRA _
            _ ≤ A ^ (2 ^ (m - 2) - 1) := pow_le_pow_right₀ hA (by omega)
        have h28 : (2 : ℝ) ^ (m * (m - 1)) ≤ (8 : ℝ) ^ (2 ^ (m - 2)) := by
          calc (2 : ℝ) ^ (m * (m - 1)) ≤ (2 : ℝ) ^ (3 * 2 ^ (m - 2)) :=
                pow_le_pow_right₀ (by norm_num) (nat_pow2_ge_prod_pred m hm3)
            _ = ((2 : ℝ) ^ 3) ^ (2 ^ (m - 2)) := by rw [pow_mul]
            _ = (8 : ℝ) ^ (2 ^ (m - 2)) := by norm_num
        rw [hR_split, hA_split, ← pow_mul]
        calc A * (R0 ^ (m - 1) * R0 ^ (2 ^ (m - 2) - (m - 1))) * (2 : ℝ) ^ (m * (m - 1))
            = A * R0 ^ (m - 1) * (R0 ^ (2 ^ (m - 2) - (m - 1)) * (2 : ℝ) ^ (m * (m - 1))) := by ring
          _ ≤ A * R0 ^ (m - 1) * (A ^ (2 ^ (m - 2) - 1) * (8 : ℝ) ^ (2 ^ (m - 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul hRA_pow h28 (by positivity) (by positivity)
          _ = R0 ^ (m - 1) * ((8 : ℝ) ^ (2 ^ (m - 2)) * (A * A ^ (2 ^ (m - 2) - 1))) := by ring
      · -- Subcase 1 ≤ s ≤ m - 2: apply IH to shifted sequence of length m - s ≥ 2
        set Ys := ∏ i ∈ Finset.range s, y i
        set Rs := R0 - ∑ i ∈ Finset.range s, y i
        have hYs_pos : 0 < Ys := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
        have hYs_lt1 : Ys < 1 := prod_lt_one hs1 (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
        have hYs_ge : (R0 / (2 : ℝ) ^ s) ^ s ≤ Ys :=
          prod_ge_pow_of_antitone (by positivity)
            (fun i j hij hjs => hanti i j hij (by omega))
            (fun _ => by simpa [hs_def] using hs0_ge)
        have hRs_ge : Ys / A ≤ Rs := hliouv s hs1 (by omega)
        have hRs_pos : 0 < Rs := lt_of_lt_of_le (by positivity) hRs_ge
        have hRs_lt : Rs < R0 := by
          have hsp : 0 < ∑ i ∈ Finset.range s, y i :=
            Finset.sum_pos (fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega))
              (Finset.nonempty_range_iff.2 (by omega))
          linarith
        set A' := A / Ys
        have hA'_ge : 1 ≤ A' := by rw [le_div_iff₀ hYs_pos]; linarith
        have hRs_le_A' : Rs ≤ A' := by
          have : A ≤ A' := by rw [le_div_iff₀ hYs_pos]; nlinarith
          linarith
        have hsum_split : ∑ i ∈ Finset.range m, y i =
            (∑ i ∈ Finset.range s, y i) + ∑ i ∈ Finset.range (m - s), y (s + i) := by
          rw [← Finset.sum_range_add, Nat.add_sub_cancel' hsm]
        have hprod_split : ∏ i ∈ Finset.range (m - 1), y i =
            Ys * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
          rw [show m - 1 = s + (m - s - 1) by omega, Finset.prod_range_add]
        have hih := ih (m - s) (by omega) (by omega) (fun i => y (s + i)) A' Rs
          hA'_ge hRs_pos hRs_le_A'
          (fun i hi => hy0 (s + i) (by omega))
          (fun i hi => hy1 (s + i) (by omega))
          (fun i j hij hj => hanti (s + i) (s + j) (by omega) (by omega))
          (by linarith)
          (fun j hj1 hjlt => by
            have hlj := hliouv (s + j) (by omega) (by omega)
            rw [Finset.prod_range_add, Finset.sum_range_add] at hlj
            have h1 : (∏ i ∈ Finset.range j, y (s + i)) / A' =
                (Ys * ∏ i ∈ Finset.range j, y (s + i)) / A := by
              dsimp only [A']; field_simp
            rw [h1]; linarith)
        rw [hprod_split]
        have hmul : Ys * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 2))) =
            A * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) := by
          have h1 : Ys * A' = A := by dsimp only [A']; field_simp
          have h2 : Rs / (8 * A') = Rs * Ys / (8 * A) := by dsimp only [A']; field_simp
          rw [← mul_assoc, h1, h2]
        have hstep : (R0 / (8 * A)) ^ (2 ^ s) ≤ Rs * Ys / (8 * A) := by
          calc (R0 / (8 * A)) ^ (2 ^ s) ≤ ((R0 / (2 : ℝ) ^ s) ^ s) ^ 2 / (8 * A ^ 2) :=
                step_ineq_U hs1 hA hR0 hRA
            _ ≤ Ys ^ 2 / (8 * A ^ 2) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact pow_le_pow_left₀ (by positivity) hYs_ge 2
            _ = (Ys / A) * Ys / (8 * A) := by ring
            _ ≤ Rs * Ys / (8 * A) := by
                apply div_le_div_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_right hRs_ge hYs_pos.le
        have hpow_step : (R0 / (8 * A)) ^ (2 ^ (m - 2)) ≤ (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) := by
          have hexp : 2 ^ s * 2 ^ (m - s - 2) = 2 ^ (m - 2) := by
            rw [← pow_add]; congr 1; omega
          rw [← hexp, pow_mul]
          exact pow_le_pow_left₀ (by positivity) hstep _
        calc A * (R0 / (8 * A)) ^ (2 ^ (m - 2))
            ≤ A * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) :=
              mul_le_mul_of_nonneg_left hpow_step hApos.le
          _ = Ys * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 2))) := hmul.symm
          _ ≤ Ys * ∏ i ∈ Finset.range (m - s - 1), y (s + i) :=
              mul_le_mul_of_nonneg_left hih hYs_pos.le

/-- **Abstract Theorem U-skip (`c_skip = 16`)**:
For `m ≥ 3`, `k < m - 1`, `A ≥ 1`, `1 / A ≤ R0 ≤ A`, and decreasing `1 > y 0 ≥ ... ≥ y (m-1) > 0`
satisfying the remainder and Liouville conditions, we have
`∏_{i ∈ (range (m-1)).erase k} y i ≥ A * (y k ^ (2^(m-2-k)) / y k) * (1 / (16 * A^2)) ^ (2^(m-3))`. -/
theorem abstract_theorem_U_skip : ∀ m : ℕ, 3 ≤ m →
    ∀ (k : ℕ), k < m - 1 →
    ∀ (y : ℕ → ℝ) (A R0 : ℝ),
      1 ≤ A → 1 / A ≤ R0 → R0 ≤ A →
      (∀ i < m, 0 < y i) → (∀ i < m, y i < 1) →
      (∀ i j, i ≤ j → j < m → y j ≤ y i) →
      (R0 < ∑ i ∈ Finset.range m, y i) →
      (∀ j, 1 ≤ j → j < m → (∏ i ∈ Finset.range j, y i) / A ≤ R0 - ∑ i ∈ Finset.range j, y i) →
      A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3)) ≤
        ∏ i ∈ (Finset.range (m - 1)).erase k, y i := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm k hk y A R0 hA hR0_lo hRA hy0 hy1 hanti hsum hliouv
    have hApos : (0 : ℝ) < A := by linarith
    have hR0 : 0 < R0 := lt_of_lt_of_le (by positivity) hR0_lo
    have hyk_pos : 0 < y k := hy0 k (by omega)
    have hyk_lt1 : y k < 1 := hy1 k (by omega)
    rcases (by omega : m = 3 ∨ 4 ≤ m) with rfl | hm4
    · -- Base case m = 3: k = 0 or k = 1
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · -- k = 0: erase 0 from {0, 1} is {1}; need y 0 / (16 A) ≤ y 1
        have her : (Finset.range 2).erase 0 = {1} := by decide
        rw [her, Finset.prod_singleton]
        have h1 : y 0 / A ≤ R0 - y 0 := by simpa using hliouv 1 (by omega) (by omega)
        have hsum3 : R0 < y 0 + y 1 + y 2 := by
          simpa [Finset.sum_range_succ, add_assoc] using hsum
        have hy21 : y 2 ≤ y 1 := hanti 1 2 (by omega) (by omega)
        have h2y1 : y 0 / A < 2 * y 1 := by linarith
        have hlhs : A * (y 0 ^ (2 ^ (3 - 2 - 0)) / y 0) * (1 / (16 * A ^ 2)) ^ (2 ^ (3 - 3)) =
            y 0 / (16 * A) := by
          rw [show 2 ^ (3 - 2 - 0) = 2 by norm_num, show 2 ^ (3 - 3) = 1 by norm_num]
          field_simp
        rw [hlhs]
        have hlt1 : y 0 / (2 * A) < y 1 := by
          rw [div_lt_iff₀ (by positivity)]
          have : y 0 / A * A = y 0 := div_mul_cancel₀ _ hApos.ne'
          nlinarith
        have hle16 : y 0 / (16 * A) ≤ y 0 / (2 * A) := by
          apply div_le_div_of_nonneg_left hyk_pos.le (by positivity); linarith
        linarith
      · -- k = 1: erase 1 from {0, 1} is {0}; need 1 / (16 A) ≤ y 0
        have her : (Finset.range 2).erase 1 = {0} := by decide
        rw [her, Finset.prod_singleton]
        have hsum3 : R0 < y 0 + y 1 + y 2 := by
          simpa [Finset.sum_range_succ, add_assoc] using hsum
        have hy10 : y 1 ≤ y 0 := hanti 0 1 (by omega) (by omega)
        have hy20 : y 2 ≤ y 0 := hanti 0 2 (by omega) (by omega)
        have hlhs : A * (y 1 ^ (2 ^ (3 - 2 - 1)) / y 1) * (1 / (16 * A ^ 2)) ^ (2 ^ (3 - 3)) =
            1 / (16 * A) := by
          rw [show 2 ^ (3 - 2 - 1) = 1 by norm_num]
          field_simp
        rw [hlhs]
        have hlt0 : 1 / (3 * A) < y 0 := by
          have : R0 / 3 < y 0 := by linarith
          have h1 : 1 / (3 * A) ≤ R0 / 3 := by
            calc 1 / (3 * A) = (1 / A) / 3 := by ring
              _ ≤ R0 / 3 := div_le_div_of_nonneg_right hR0_lo (by norm_num)
          linarith
        have hle16 : 1 / (16 * A) ≤ 1 / (3 * A) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity); linarith
        linarith
    · -- Induction step m ≥ 4
      obtain ⟨s0, hs0_lt, hs0_ge⟩ := dyadic_pigeonhole hR0 hsum
      set s := s0 + 1 with hs_def
      have hs_eq : s = s0 + 1 := rfl
      have hs1 : 1 ≤ s := by omega
      have hsm : s ≤ m := by omega
      have hs0_geA : (1 : ℝ) / ((2 : ℝ) ^ s * A) ≤ y s0 := by
        calc (1 : ℝ) / ((2 : ℝ) ^ s * A) = (1 / A) / (2 : ℝ) ^ s := by ring
          _ ≤ R0 / (2 : ℝ) ^ s := div_le_div_of_nonneg_right hR0_lo (by positivity)
          _ ≤ y s0 := hs0_ge
      -- Split on s vs k + 1 and m - 2
      rcases (by omega : s ≤ k ∨ s = k + 1 ∨ (k + 2 ≤ s ∧ s ≤ m - 2) ∨ (s = m - 1 ∨ s = m)) with
        hsk | hsk_eq | ⟨hsk_gt, hs_le_m2⟩ | hs_tail
      · -- Case A: 1 ≤ s ≤ k (peel s terms before index k!)
        set Ys := ∏ i ∈ Finset.range s, y i
        set Rs := R0 - ∑ i ∈ Finset.range s, y i
        have hYs_pos : 0 < Ys := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
        have hYs_lt1 : Ys < 1 := prod_lt_one hs1 (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
        have hYs_ge : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ s ≤ Ys :=
          prod_ge_pow_of_antitone (by positivity)
            (fun i j hij hjs => hanti i j hij (by omega))
            (fun _ => by simpa [hs_def] using hs0_geA)
        have hRs_ge : Ys / A ≤ Rs := hliouv s hs1 (by omega)
        have hRs_pos : 0 < Rs := lt_of_lt_of_le (by positivity) hRs_ge
        have hprod_erase : ∏ i ∈ (Finset.range (m - 1)).erase k, y i =
            Ys * ∏ i ∈ (Finset.range (m - s - 1)).erase (k - s), y (s + i) := by
          have hk_mem : k ∈ Finset.range (m - 1) := Finset.mem_range.2 hk
          have hks_mem : k - s ∈ Finset.range (m - s - 1) := Finset.mem_range.2 (by omega)
          have h1 := Finset.mul_prod_erase (Finset.range (m - 1)) y hk_mem
          have h2 := Finset.mul_prod_erase (Finset.range (m - s - 1)) (fun i => y (s + i)) hks_mem
          have hsplit : ∏ i ∈ Finset.range (m - 1), y i =
              Ys * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
            rw [show m - 1 = s + (m - s - 1) by omega, Finset.prod_range_add]
          have hyk_eq : y (s + (k - s)) = y k := by congr 1; omega
          rw [hyk_eq] at h2
          apply mul_left_cancel₀ hyk_pos.ne'
          calc y k * ∏ i ∈ (Finset.range (m - 1)).erase k, y i
              = ∏ i ∈ Finset.range (m - 1), y i := h1
            _ = Ys * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := hsplit
            _ = Ys * (y k * ∏ i ∈ (Finset.range (m - s - 1)).erase (k - s), y (s + i)) := by rw [← h2]
            _ = y k * (Ys * ∏ i ∈ (Finset.range (m - s - 1)).erase (k - s), y (s + i)) := by ring
        rw [hprod_erase]
        rcases (by omega : m - s = 2 ∨ 3 ≤ m - s) with hms2 | hms3
        · -- Subcase m - s = 2 ⇒ k = m - 2, s = m - 2, erase is empty!
          have hks0 : k - s = 0 := by omega
          have her : (Finset.range (m - s - 1)).erase (k - s) = ∅ := by
            rw [show m - s - 1 = 1 by omega, hks0]; decide
          rw [her, Finset.prod_empty, mul_one]
          have hexp0 : 2 ^ (m - 2 - k) = 1 := by rw [show m - 2 - k = 0 by omega]; norm_num
          rw [hexp0, pow_one, div_self hyk_pos.ne', mul_one]
          refine le_trans ?_ hYs_ge
          rw [div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h2s : (2 : ℝ) ^ (s * s) ≤ (16 : ℝ) ^ (2 ^ (s - 1)) := by
            calc (2 : ℝ) ^ (s * s) ≤ (2 : ℝ) ^ (4 * 2 ^ (s - 1)) :=
                  pow_le_pow_right₀ (by norm_num) (nat_pow2_4_ge_sq s hs1)
              _ = ((2 : ℝ) ^ 4) ^ (2 ^ (s - 1)) := by rw [pow_mul]
              _ = (16 : ℝ) ^ (2 ^ (s - 1)) := by norm_num
          have hs_eq : m - 3 = s - 1 := by omega
          rw [hs_eq, ← pow_mul, ← pow_mul]
          have hA_exp : s + 1 ≤ 2 * 2 ^ (s - 1) := by
            have := nat_2pow_ge_2mul s hs1
            have : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            omega
          have hA_le : A * A ^ s ≤ A ^ (2 * 2 ^ (s - 1)) := by
            rw [← pow_succ']; exact pow_le_pow_right₀ hA hA_exp
          calc A * ((2 : ℝ) ^ (s * s) * A ^ s)
              = (2 : ℝ) ^ (s * s) * (A * A ^ s) := by ring
            _ ≤ (16 : ℝ) ^ (2 ^ (s - 1)) * A ^ (2 * 2 ^ (s - 1)) :=
                mul_le_mul h2s hA_le (by positivity) (by positivity)
            _ = 1 * ((16 : ℝ) ^ (2 ^ (s - 1)) * A ^ (2 * 2 ^ (s - 1))) := by ring
        · -- Subcase m - s ≥ 3: apply IH to shifted sequence of length m - s and index k - s
          set A' := A / Ys
          have hA'_ge : 1 ≤ A' := by rw [le_div_iff₀ hYs_pos]; linarith
          have hRs_lo' : 1 / A' ≤ Rs := by
            have : 1 / A' = Ys / A := by dsimp only [A']; field_simp
            rw [this]; exact hRs_ge
          have hRs_lt : Rs < R0 := by
            have hsp : 0 < ∑ i ∈ Finset.range s, y i :=
              Finset.sum_pos (fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega))
                (Finset.nonempty_range_iff.2 (by omega))
            linarith
          have hRs_le_A' : Rs ≤ A' := by
            have : A ≤ A' := by rw [le_div_iff₀ hYs_pos]; nlinarith
            linarith
          have hsum_split : ∑ i ∈ Finset.range m, y i =
              (∑ i ∈ Finset.range s, y i) + ∑ i ∈ Finset.range (m - s), y (s + i) := by
            rw [← Finset.sum_range_add, Nat.add_sub_cancel' hsm]
          have hih := ih (m - s) (by omega) hms3 (k - s) (by omega) (fun i => y (s + i)) A' Rs
            hA'_ge hRs_lo' hRs_le_A'
            (fun i hi => hy0 (s + i) (by omega))
            (fun i hi => hy1 (s + i) (by omega))
            (fun i j hij hj => hanti (s + i) (s + j) (by omega) (by omega))
            (by linarith)
            (fun j hj1 hjlt => by
              have hlj := hliouv (s + j) (by omega) (by omega)
              rw [Finset.prod_range_add, Finset.sum_range_add] at hlj
              have h1 : (∏ i ∈ Finset.range j, y (s + i)) / A' =
                  (Ys * ∏ i ∈ Finset.range j, y (s + i)) / A := by
                dsimp only [A']; field_simp
              rw [h1]; linarith)
          have hyk_eq : y (s + (k - s)) = y k := by congr 1; omega
          have hexp_eq : m - s - 2 - (k - s) = m - 2 - k := by omega
          rw [hyk_eq, hexp_eq] at hih
          have hmul : Ys * (A' * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A' ^ 2)) ^ (2 ^ (m - s - 3))) =
              A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (Ys ^ 2 / (16 * A ^ 2)) ^ (2 ^ (m - s - 3)) := by
            have h1 : Ys * A' = A := by dsimp only [A']; field_simp
            have h2 : 1 / (16 * A' ^ 2) = Ys ^ 2 / (16 * A ^ 2) := by dsimp only [A']; field_simp
            rw [h2]; calc Ys * (A' * (y k ^ (2 ^ (m - 2 - k)) / y k) * (Ys ^ 2 / (16 * A ^ 2)) ^ (2 ^ (m - s - 3)))
                = (Ys * A') * (y k ^ (2 ^ (m - 2 - k)) / y k) * (Ys ^ 2 / (16 * A ^ 2)) ^ (2 ^ (m - s - 3)) := by ring
              _ = _ := by rw [h1]
          have hstep : (1 / (16 * A ^ 2)) ^ (2 ^ s) ≤ Ys ^ 2 / (16 * A ^ 2) := by
            have hYs2 : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ (2 * s) ≤ Ys ^ 2 := by
              rw [mul_comm 2 s, pow_mul]; exact pow_le_pow_left₀ (by positivity) hYs_ge 2
            refine le_trans ?_ (div_le_div_of_nonneg_right hYs2 (by positivity))
            rw [div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, div_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have h16_split : (16 : ℝ) ^ (2 ^ s) = 16 * (16 : ℝ) ^ (2 ^ s - 1) := by
              have h1s : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
              rw [← pow_succ', Nat.sub_add_cancel h1s]
            have h2_16 : (2 : ℝ) ^ (2 * s * s) ≤ (16 : ℝ) ^ (2 ^ s - 1) := by
              calc (2 : ℝ) ^ (2 * s * s) ≤ (2 : ℝ) ^ (3 * (2 ^ s - 1)) :=
                    pow_le_pow_right₀ (by norm_num) (nat_pow2_sub_ge_2sq s hs1)
                _ ≤ (2 : ℝ) ^ (4 * (2 ^ s - 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
                _ = ((2 : ℝ) ^ 4) ^ (2 ^ s - 1) := by rw [pow_mul]
                _ = (16 : ℝ) ^ (2 ^ s - 1) := by norm_num
            have hA_exp : 2 * s + 2 ≤ 2 * 2 ^ s := by
              have := nat_2pow_ge_2mul s hs1; omega
            rw [← pow_mul, ← pow_mul, h16_split]
            have hA_le : A ^ (2 * s) * A ^ 2 ≤ A ^ (2 * 2 ^ s) := by
              rw [← pow_add]; exact pow_le_pow_right₀ hA hA_exp
            have hs2_eq : s * (2 * s) = 2 * s * s := by ring
            rw [hs2_eq]
            calc 1 * ((2 : ℝ) ^ (2 * s * s) * A ^ (2 * s) * (16 * A ^ 2))
                = 16 * ((2 : ℝ) ^ (2 * s * s) * (A ^ (2 * s) * A ^ 2)) := by ring
              _ ≤ 16 * ((16 : ℝ) ^ (2 ^ s - 1) * A ^ (2 * 2 ^ s)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2_16 hA_le (by positivity) (by positivity)) (by norm_num)
              _ = 1 * (16 * (16 : ℝ) ^ (2 ^ s - 1) * A ^ (2 * 2 ^ s)) := by ring
          have hpow_step : (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3)) ≤ (Ys ^ 2 / (16 * A ^ 2)) ^ (2 ^ (m - s - 3)) := by
            have hexp : 2 ^ s * 2 ^ (m - s - 3) = 2 ^ (m - 3) := by
              rw [← pow_add]; congr 1; omega
            rw [← hexp, pow_mul]
            exact pow_le_pow_left₀ (by positivity) hstep _
          calc A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
              ≤ A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (Ys ^ 2 / (16 * A ^ 2)) ^ (2 ^ (m - s - 3)) :=
                mul_le_mul_of_nonneg_left hpow_step (by positivity)
            _ = Ys * (A' * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A' ^ 2)) ^ (2 ^ (m - s - 3))) := hmul.symm
            _ ≤ Ys * ∏ i ∈ (Finset.range (m - s - 1)).erase (k - s), y (s + i) :=
                mul_le_mul_of_nonneg_left hih hYs_pos.le
      · -- Case B: s = k + 1 (pigeonhole hits y k itself!)
        rcases (by omega : k = m - 2 ∨ k ≤ m - 3) with rfl | hk_le
        · -- k = m - 2, s = m - 1: erase (m-2) from range(m-1) is range(m-2)
          have her : (Finset.range (m - 1)).erase (m - 2) = Finset.range (m - 2) := by
            ext i; simp only [Finset.mem_erase, Finset.mem_range]; omega
          rw [her]
          have hYm2 : ((1 : ℝ) / ((2 : ℝ) ^ (m - 1) * A)) ^ (m - 2) ≤ ∏ i ∈ Finset.range (m - 2), y i :=
            prod_ge_pow_of_antitone (by positivity)
              (fun i j hij hjs => hanti i j hij (by omega))
              (fun _ => by
                have h1 : (1 : ℝ) / ((2 : ℝ) ^ (m - 1) * A) ≤ y (m - 2) := by
                  simpa [show s = m - 1 by omega, show s0 = m - 2 by omega] using hs0_geA
                exact h1.trans (hanti (m - 2 - 1) (m - 2) (by omega) (by omega)))
          have hexp0 : 2 ^ (m - 2 - (m - 2)) = 1 := by simp
          rw [hexp0, pow_one, div_self hyk_pos.ne', mul_one]
          refine le_trans ?_ hYm2
          rw [div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, mul_one_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h2_16 : (2 : ℝ) ^ ((m - 1) * (m - 2)) ≤ (16 : ℝ) ^ (2 ^ (m - 3)) := by
            calc (2 : ℝ) ^ ((m - 1) * (m - 2)) ≤ (2 : ℝ) ^ (m * (m - 2)) :=
                  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega))
              _ ≤ (2 : ℝ) ^ (4 * 2 ^ (m - 3)) := pow_le_pow_right₀ (by norm_num) (nat_pow2_4_ge_m_sub2 m hm4)
              _ = ((2 : ℝ) ^ 4) ^ (2 ^ (m - 3)) := by rw [pow_mul]
              _ = (16 : ℝ) ^ (2 ^ (m - 3)) := by norm_num
          have hA_exp : m - 1 ≤ 2 * 2 ^ (m - 3) := by
            have := nat_2pow_sub2_ge_m m hm4
            have : 2 * 2 ^ (m - 3) = 2 ^ (m - 2) := by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
            omega
          rw [← pow_mul, ← pow_mul]
          have hA_le : A * A ^ (m - 2) ≤ A ^ (2 * 2 ^ (m - 3)) := by
            rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]; exact pow_le_pow_right₀ hA hA_exp
          calc A * ((2 : ℝ) ^ ((m - 1) * (m - 2)) * A ^ (m - 2))
              = (2 : ℝ) ^ ((m - 1) * (m - 2)) * (A * A ^ (m - 2)) := by ring
            _ ≤ (16 : ℝ) ^ (2 ^ (m - 3)) * A ^ (2 * 2 ^ (m - 3)) :=
                mul_le_mul h2_16 hA_le (by positivity) (by positivity)
            _ = 1 * ((16 : ℝ) ^ (2 ^ (m - 3)) * A ^ (2 * 2 ^ (m - 3))) := by ring
        · -- k ≤ m - 3, s = k + 1 ≤ m - 2: apply abstract_theorem_U_init to m - s ≥ 2 terms!
          set Yk := ∏ i ∈ Finset.range s, y i
          set Yk1 := ∏ i ∈ Finset.range k, y i
          set Rk := R0 - ∑ i ∈ Finset.range s, y i
          have hYk_eq : Yk = Yk1 * y k := by
            dsimp only [Yk, Yk1]; rw [hsk_eq, Finset.prod_range_succ]
          have hYk_pos : 0 < Yk := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
          have hYk1_pos : 0 < Yk1 := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
          have hYk_lt1 : Yk < 1 := prod_lt_one hs1 (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
          have hRk_ge : Yk / A ≤ Rk := hliouv s hs1 (by omega)
          have hRk_pos : 0 < Rk := lt_of_lt_of_le (by positivity) hRk_ge
          have hRk_lt : Rk < R0 := by
            have hsp : 0 < ∑ i ∈ Finset.range s, y i :=
              Finset.sum_pos (fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega))
                (Finset.nonempty_range_iff.2 (by omega))
            linarith
          have hYk1_ge : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ k ≤ Yk1 :=
            prod_ge_pow_of_antitone (by positivity)
              (fun i j hij hjs => hanti i j hij (by omega))
              (fun hkpos => hs0_geA.trans (hanti (k - 1) s0 (by omega) (by omega)))
          set A' := A / Yk
          have hA'_ge : 1 ≤ A' := by rw [le_div_iff₀ hYk_pos]; linarith
          have hRk_le_A' : Rk ≤ A' := by
            have : A ≤ A' := by rw [le_div_iff₀ hYk_pos]; nlinarith
            linarith
          have hsum_split : ∑ i ∈ Finset.range m, y i =
              (∑ i ∈ Finset.range s, y i) + ∑ i ∈ Finset.range (m - s), y (s + i) := by
            rw [← Finset.sum_range_add, Nat.add_sub_cancel' hsm]
          have hinit := abstract_theorem_U_init (m - s) (by omega) (fun i => y (s + i)) A' Rk
            hA'_ge hRk_pos hRk_le_A'
            (fun i hi => hy0 (s + i) (by omega))
            (fun i hi => hy1 (s + i) (by omega))
            (fun i j hij hj => hanti (s + i) (s + j) (by omega) (by omega))
            (by linarith)
            (fun j hj1 hjlt => by
              have hlj := hliouv (s + j) (by omega) (by omega)
              rw [Finset.prod_range_add, Finset.sum_range_add] at hlj
              have h1 : (∏ i ∈ Finset.range j, y (s + i)) / A' =
                  (Yk * ∏ i ∈ Finset.range j, y (s + i)) / A := by
                dsimp only [A']; field_simp
              rw [h1]; linarith)
          have hprod_erase : ∏ i ∈ (Finset.range (m - 1)).erase k, y i =
              Yk1 * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
            have hk_mem : k ∈ Finset.range (m - 1) := Finset.mem_range.2 hk
            have h1 := Finset.mul_prod_erase (Finset.range (m - 1)) y hk_mem
            have hsplit : ∏ i ∈ Finset.range (m - 1), y i =
                Yk * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
              rw [show m - 1 = s + (m - s - 1) by omega, Finset.prod_range_add]
            apply mul_left_cancel₀ hyk_pos.ne'
            rw [h1, hsplit, hYk_eq]; ring
          rw [hprod_erase]
          have hmul : Yk1 * (A' * (Rk / (8 * A')) ^ (2 ^ (m - s - 2))) =
              (A / y k) * (Rk * Yk / (8 * A)) ^ (2 ^ (m - s - 2)) := by
            have h1 : Yk1 * A' = A / y k := by dsimp only [A']; rw [hYk_eq]; field_simp
            have h2 : Rk / (8 * A') = Rk * Yk / (8 * A) := by dsimp only [A']; field_simp
            rw [← mul_assoc, h1, h2]
          have hinner : y k ^ 2 * (1 / (16 * A ^ 2)) ^ (2 ^ k) ≤ Rk * Yk / (8 * A) := by
            have h1 : Yk1 ^ 2 / (8 * A ^ 2) * y k ^ 2 ≤ Rk * Yk / (8 * A) := by
              calc Yk1 ^ 2 / (8 * A ^ 2) * y k ^ 2 = (Yk / A) * Yk / (8 * A) := by rw [hYk_eq]; ring
                _ ≤ Rk * Yk / (8 * A) := by
                    apply div_le_div_of_nonneg_right _ (by positivity)
                    exact mul_le_mul_of_nonneg_right hRk_ge hYk_pos.le
            refine le_trans ?_ h1
            rw [mul_comm (y k ^ 2), mul_le_mul_iff_left₀ (by positivity)]
            have hYk1_sq : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ (2 * k) ≤ Yk1 ^ 2 := by
              rw [mul_comm 2 k, pow_mul]; exact pow_le_pow_left₀ (by positivity) hYk1_ge 2
            refine le_trans ?_ (div_le_div_of_nonneg_right hYk1_sq (by positivity))
            rw [div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, div_div,
              div_le_div_iff₀ (by positivity) (by positivity)]
            have h2_16 : 8 * (2 : ℝ) ^ (2 * s * k) ≤ (16 : ℝ) ^ (2 ^ k) := by
              have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
              rw [h8, ← pow_add]
              calc (2 : ℝ) ^ (3 + 2 * s * k) ≤ (2 : ℝ) ^ (4 * 2 ^ (s - 1)) := by
                    apply pow_le_pow_right₀ (by norm_num)
                    simpa [show s - 1 = k by omega] using nat_pow2_4_ge_3_add s hs1
                _ = ((2 : ℝ) ^ 4) ^ (2 ^ k) := by rw [pow_mul, show s - 1 = k by omega]
                _ = (16 : ℝ) ^ (2 ^ k) := by norm_num
            have hA_exp : 2 * k + 2 ≤ 2 * 2 ^ k := by
              have := nat_2pow_ge_2mul s hs1
              have : 2 * 2 ^ k = 2 ^ s := by rw [hsk_eq, pow_succ']
              omega
            rw [← pow_mul, ← pow_mul]
            have hA_le : A ^ (2 * k) * A ^ 2 ≤ A ^ (2 * 2 ^ k) := by
              rw [← pow_add]; exact pow_le_pow_right₀ hA hA_exp
            have hsk2 : s * (2 * k) = 2 * s * k := by ring
            rw [hsk2]
            calc 1 * ((2 : ℝ) ^ (2 * s * k) * A ^ (2 * k) * (8 * A ^ 2))
                = (8 * (2 : ℝ) ^ (2 * s * k)) * (A ^ (2 * k) * A ^ 2) := by ring
              _ ≤ (16 : ℝ) ^ (2 ^ k) * A ^ (2 * 2 ^ k) :=
                  mul_le_mul h2_16 hA_le (by positivity) (by positivity)
              _ = 1 * ((16 : ℝ) ^ (2 ^ k) * A ^ (2 * 2 ^ k)) := by ring
          have hpow_inner : y k ^ (2 ^ (m - 2 - k)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3)) ≤
              (Rk * Yk / (8 * A)) ^ (2 ^ (m - s - 2)) := by
            have hexp1 : 2 * 2 ^ (m - s - 2) = 2 ^ (m - 2 - k) := by
              rw [← pow_succ']; congr 1; omega
            have hexp2 : 2 ^ k * 2 ^ (m - s - 2) = 2 ^ (m - 3) := by
              rw [← pow_add]; congr 1; omega
            calc y k ^ (2 ^ (m - 2 - k)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
                = (y k ^ 2 * (1 / (16 * A ^ 2)) ^ (2 ^ k)) ^ (2 ^ (m - s - 2)) := by
                  rw [mul_pow, ← pow_mul, ← pow_mul, hexp1, hexp2]
              _ ≤ (Rk * Yk / (8 * A)) ^ (2 ^ (m - s - 2)) :=
                  pow_le_pow_left₀ (by positivity) hinner _
          calc A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
              = (A / y k) * (y k ^ (2 ^ (m - 2 - k)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))) := by ring
            _ ≤ (A / y k) * (Rk * Yk / (8 * A)) ^ (2 ^ (m - s - 2)) :=
                mul_le_mul_of_nonneg_left hpow_inner (by positivity)
            _ = Yk1 * (A' * (Rk / (8 * A')) ^ (2 ^ (m - s - 2))) := hmul.symm
            _ ≤ Yk1 * ∏ i ∈ Finset.range (m - s - 1), y (s + i) :=
                mul_le_mul_of_nonneg_left hinit hYk1_pos.le
      · -- Case C1: k + 2 ≤ s ≤ m - 2 (pigeonhole hits strictly after k, before m - 1!)
        set Ys := ∏ i ∈ Finset.range s, y i
        set Rs := R0 - ∑ i ∈ Finset.range s, y i
        have hYs_pos : 0 < Ys := Finset.prod_pos fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega)
        have hYs_lt1 : Ys < 1 := prod_lt_one hs1 (fun i hi => hy0 i (by omega)) (fun i hi => hy1 i (by omega))
        have hRs_ge : Ys / A ≤ Rs := hliouv s hs1 (by omega)
        have hRs_pos : 0 < Rs := lt_of_lt_of_le (by positivity) hRs_ge
        have hRs_lt : Rs < R0 := by
          have hsp : 0 < ∑ i ∈ Finset.range s, y i :=
            Finset.sum_pos (fun i hi => hy0 i (by have := Finset.mem_range.1 hi; omega))
              (Finset.nonempty_range_iff.2 (by omega))
          linarith
        -- Write Ys = y k * Ys_er where Ys_er = ∏_{(range s).erase k} y i ≥ (1/(2^s A))^(s-1)
        set Ys_er := ∏ i ∈ (Finset.range s).erase k, y i
        have hk_s : k ∈ Finset.range s := Finset.mem_range.2 (by omega)
        have hYs_fac : y k * Ys_er = Ys := Finset.mul_prod_erase (Finset.range s) y hk_s
        have hYs_er_pos : 0 < Ys_er := Finset.prod_pos fun i hi =>
          hy0 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega)
        have hYs_er_ge : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ (s - 1) ≤ Ys_er := by
          have hcard : ((Finset.range s).erase k).card = s - 1 := by
            rw [Finset.card_erase_of_mem hk_s, Finset.card_range]
          calc ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ (s - 1)
              = ∏ _i ∈ (Finset.range s).erase k, ((1 : ℝ) / ((2 : ℝ) ^ s * A)) := by
                rw [Finset.prod_const, hcard]
            _ ≤ ∏ i ∈ (Finset.range s).erase k, y i := by
                apply Finset.prod_le_prod (fun _ _ => by positivity)
                intro i hi
                have hi' : i < s := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
                exact hs0_geA.trans (hanti i s0 (by omega) (by omega))
        set A' := A / Ys
        have hA'_ge : 1 ≤ A' := by rw [le_div_iff₀ hYs_pos]; linarith
        have hRs_le_A' : Rs ≤ A' := by
          have : A ≤ A' := by rw [le_div_iff₀ hYs_pos]; nlinarith
          linarith
        have hsum_split : ∑ i ∈ Finset.range m, y i =
            (∑ i ∈ Finset.range s, y i) + ∑ i ∈ Finset.range (m - s), y (s + i) := by
          rw [← Finset.sum_range_add, Nat.add_sub_cancel' hsm]
        have hinit := abstract_theorem_U_init (m - s) (by omega) (fun i => y (s + i)) A' Rs
          hA'_ge hRs_pos hRs_le_A'
          (fun i hi => hy0 (s + i) (by omega))
          (fun i hi => hy1 (s + i) (by omega))
          (fun i j hij hj => hanti (s + i) (s + j) (by omega) (by omega))
          (by linarith)
          (fun j hj1 hjlt => by
            have hlj := hliouv (s + j) (by omega) (by omega)
            rw [Finset.prod_range_add, Finset.sum_range_add] at hlj
            have h1 : (∏ i ∈ Finset.range j, y (s + i)) / A' =
                (Ys * ∏ i ∈ Finset.range j, y (s + i)) / A := by
              dsimp only [A']; field_simp
            rw [h1]; linarith)
        have hprod_erase : ∏ i ∈ (Finset.range (m - 1)).erase k, y i =
            Ys_er * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
          have hk_mem : k ∈ Finset.range (m - 1) := Finset.mem_range.2 hk
          have h1 := Finset.mul_prod_erase (Finset.range (m - 1)) y hk_mem
          have hsplit : ∏ i ∈ Finset.range (m - 1), y i =
              Ys * ∏ i ∈ Finset.range (m - s - 1), y (s + i) := by
            rw [show m - 1 = s + (m - s - 1) by omega, Finset.prod_range_add]
          apply mul_left_cancel₀ hyk_pos.ne'
          rw [h1, hsplit, ← hYs_fac]; ring
        rw [hprod_erase]
        have hmul : Ys_er * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 2))) =
            (A / y k) * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) := by
          have h1 : Ys_er * A' = A / y k := by dsimp only [A']; rw [← hYs_fac]; field_simp
          have h2 : Rs / (8 * A') = Rs * Ys / (8 * A) := by dsimp only [A']; field_simp
          rw [← mul_assoc, h1, h2]
        have hinner : y k ^ 2 * (1 / (16 * A ^ 2)) ^ (2 ^ (s - 1)) ≤ Rs * Ys / (8 * A) := by
          have h1 : Ys_er ^ 2 / (8 * A ^ 2) * y k ^ 2 ≤ Rs * Ys / (8 * A) := by
            calc Ys_er ^ 2 / (8 * A ^ 2) * y k ^ 2 = (Ys / A) * Ys / (8 * A) := by rw [← hYs_fac]; ring
              _ ≤ Rs * Ys / (8 * A) := by
                  apply div_le_div_of_nonneg_right _ (by positivity)
                  exact mul_le_mul_of_nonneg_right hRs_ge hYs_pos.le
          refine le_trans ?_ h1
          rw [mul_comm (y k ^ 2), mul_le_mul_iff_left₀ (by positivity)]
          have hsq : ((1 : ℝ) / ((2 : ℝ) ^ s * A)) ^ (2 * (s - 1)) ≤ Ys_er ^ 2 := by
            rw [mul_comm 2 (s - 1), pow_mul]; exact pow_le_pow_left₀ (by positivity) hYs_er_ge 2
          refine le_trans ?_ (div_le_div_of_nonneg_right hsq (by positivity))
          rw [div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, div_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have h2_16 : 8 * (2 : ℝ) ^ (2 * s * (s - 1)) ≤ (16 : ℝ) ^ (2 ^ (s - 1)) := by
            have h8 : (8 : ℝ) = 2 ^ 3 := by norm_num
            rw [h8, ← pow_add]
            calc (2 : ℝ) ^ (3 + 2 * s * (s - 1)) ≤ (2 : ℝ) ^ (4 * 2 ^ (s - 1)) :=
                  pow_le_pow_right₀ (by norm_num) (nat_pow2_4_ge_3_add s hs1)
              _ = ((2 : ℝ) ^ 4) ^ (2 ^ (s - 1)) := by rw [pow_mul]
              _ = (16 : ℝ) ^ (2 ^ (s - 1)) := by norm_num
          have hA_exp : 2 * (s - 1) + 2 ≤ 2 * 2 ^ (s - 1) := by
            have := nat_2pow_ge_2mul s hs1
            have : 2 * 2 ^ (s - 1) = 2 ^ s := by rw [← pow_succ', Nat.sub_add_cancel hs1]
            omega
          rw [← pow_mul, ← pow_mul]
          have hA_le : A ^ (2 * (s - 1)) * A ^ 2 ≤ A ^ (2 * 2 ^ (s - 1)) := by
            rw [← pow_add]; exact pow_le_pow_right₀ hA hA_exp
          have hs2 : s * (2 * (s - 1)) = 2 * s * (s - 1) := by ring
          rw [hs2]
          calc 1 * ((2 : ℝ) ^ (2 * s * (s - 1)) * A ^ (2 * (s - 1)) * (8 * A ^ 2))
              = (8 * (2 : ℝ) ^ (2 * s * (s - 1))) * (A ^ (2 * (s - 1)) * A ^ 2) := by ring
            _ ≤ (16 : ℝ) ^ (2 ^ (s - 1)) * A ^ (2 * 2 ^ (s - 1)) :=
                mul_le_mul h2_16 hA_le (by positivity) (by positivity)
            _ = 1 * ((16 : ℝ) ^ (2 ^ (s - 1)) * A ^ (2 * 2 ^ (s - 1))) := by ring
        -- Compare y k^(2^(m-2-k)) ≤ y k^(2^(m-s-1)) since y k < 1 and m - s - 1 ≤ m - 2 - k!
        have hyk_pow : y k ^ (2 ^ (m - 2 - k)) ≤ y k ^ (2 ^ (m - s - 1)) :=
          pow_le_pow_of_le_one hyk_pos.le hyk_lt1.le (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hpow_inner : y k ^ (2 ^ (m - s - 1)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3)) ≤
            (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) := by
          have hexp1 : 2 * 2 ^ (m - s - 2) = 2 ^ (m - s - 1) := by
            rw [← pow_succ']; congr 1; omega
          have hexp2 : 2 ^ (s - 1) * 2 ^ (m - s - 2) = 2 ^ (m - 3) := by
            rw [← pow_add]; congr 1; omega
          calc y k ^ (2 ^ (m - s - 1)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
              = (y k ^ 2 * (1 / (16 * A ^ 2)) ^ (2 ^ (s - 1))) ^ (2 ^ (m - s - 2)) := by
                rw [mul_pow, ← pow_mul, ← pow_mul, hexp1, hexp2]
            _ ≤ (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) :=
                pow_le_pow_left₀ (by positivity) hinner _
        calc A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
            = (A / y k) * (y k ^ (2 ^ (m - 2 - k)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))) := by ring
          _ ≤ (A / y k) * (y k ^ (2 ^ (m - s - 1)) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_right hyk_pow (by positivity)
          _ ≤ (A / y k) * (Rs * Ys / (8 * A)) ^ (2 ^ (m - s - 2)) :=
              mul_le_mul_of_nonneg_left hpow_inner (by positivity)
          _ = Ys_er * (A' * (Rs / (8 * A')) ^ (2 ^ (m - s - 2))) := hmul.symm
          _ ≤ Ys_er * ∏ i ∈ Finset.range (m - s - 1), y (s + i) :=
              mul_le_mul_of_nonneg_left hinit hYs_er_pos.le
      · -- Case C2: s = m - 1 or s = m (every term in (range (m-1)).erase k is ≥ y s0 ≥ 1/(2^m A))
        have hcard : ((Finset.range (m - 1)).erase k).card = m - 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_range.2 hk), Finset.card_range]; omega
        have hYm2 : ((1 : ℝ) / ((2 : ℝ) ^ m * A)) ^ (m - 2) ≤
            ∏ i ∈ (Finset.range (m - 1)).erase k, y i := by
          calc ((1 : ℝ) / ((2 : ℝ) ^ m * A)) ^ (m - 2)
              = ∏ _i ∈ (Finset.range (m - 1)).erase k, ((1 : ℝ) / ((2 : ℝ) ^ m * A)) := by
                rw [Finset.prod_const, hcard]
            _ ≤ ∏ i ∈ (Finset.range (m - 1)).erase k, y i := by
                apply Finset.prod_le_prod (fun _ _ => by positivity)
                intro i hi
                have hi' : i < m - 1 := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
                have hle_m : (1 : ℝ) / ((2 : ℝ) ^ m * A) ≤ (1 : ℝ) / ((2 : ℝ) ^ s * A) := by
                  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hApos.le
                exact hle_m.trans (hs0_geA.trans (hanti i s0 (by omega) (by omega)))
        -- Since y k < 1 and 2^(m-2-k) ≥ 1, y k^(2^(m-2-k)) / y k ≤ 1!
        have hyk_le1 : y k ^ (2 ^ (m - 2 - k)) / y k ≤ 1 := by
          rw [div_le_one hyk_pos]
          have h1e : 1 ≤ 2 ^ (m - 2 - k) := Nat.one_le_pow _ _ (by norm_num)
          calc y k ^ (2 ^ (m - 2 - k)) ≤ y k ^ 1 := pow_le_pow_of_le_one hyk_pos.le hyk_lt1.le h1e
            _ = y k := pow_one _
        refine le_trans ?_ hYm2
        calc A * (y k ^ (2 ^ (m - 2 - k)) / y k) * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3))
            ≤ A * 1 * (1 / (16 * A ^ 2)) ^ (2 ^ (m - 3)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hyk_le1 hApos.le
          _ ≤ ((1 : ℝ) / ((2 : ℝ) ^ m * A)) ^ (m - 2) := by
              rw [mul_one, div_pow, one_pow, mul_pow, div_pow, one_pow, mul_pow, mul_one_div,
                div_le_div_iff₀ (by positivity) (by positivity)]
              have h2_16 : (2 : ℝ) ^ (m * (m - 2)) ≤ (16 : ℝ) ^ (2 ^ (m - 3)) := by
                calc (2 : ℝ) ^ (m * (m - 2)) ≤ (2 : ℝ) ^ (4 * 2 ^ (m - 3)) :=
                      pow_le_pow_right₀ (by norm_num) (nat_pow2_4_ge_m_sub2 m hm4)
                  _ = ((2 : ℝ) ^ 4) ^ (2 ^ (m - 3)) := by rw [pow_mul]
                  _ = (16 : ℝ) ^ (2 ^ (m - 3)) := by norm_num
              have hA_exp : m - 1 ≤ 2 * 2 ^ (m - 3) := by
                have := nat_2pow_sub2_ge_m m hm4
                have : 2 * 2 ^ (m - 3) = 2 ^ (m - 2) := by rw [← pow_succ', show m - 3 + 1 = m - 2 by omega]
                omega
              rw [← pow_mul, ← pow_mul]
              have hA_le : A * A ^ (m - 2) ≤ A ^ (2 * 2 ^ (m - 3)) := by
                rw [← pow_succ', show m - 2 + 1 = m - 1 by omega]; exact pow_le_pow_right₀ hA hA_exp
              calc A * ((2 : ℝ) ^ (m * (m - 2)) * A ^ (m - 2))
                  = (2 : ℝ) ^ (m * (m - 2)) * (A * A ^ (m - 2)) := by ring
                _ ≤ (16 : ℝ) ^ (2 ^ (m - 3)) * A ^ (2 * 2 ^ (m - 3)) :=
                    mul_le_mul h2_16 hA_le (by positivity) (by positivity)
                _ = 1 * ((16 : ℝ) ^ (2 ^ (m - 3)) * A ^ (2 * 2 ^ (m - 3))) := by ring

/-! ## Section 3: Euler-Product Bridge, Lemma G1, and Lemma NM -/

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hx)
  rw [Real.log_inv] at h
  linarith

private lemma log_div_ge_sub_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) / a ≤ Real.log (a / b) := by
  have h := one_sub_inv_le_log (div_pos ha hb)
  have h1 : 1 - (a / b)⁻¹ = (a - b) / a := by field_simp
  rwa [h1] at h

private lemma log_euler_bounds {v : ℕ} (hv : 2 ≤ v) :
    1 / (v : ℝ) ≤ Real.log ((v : ℝ) / ((v : ℝ) - 1)) ∧
    Real.log ((v : ℝ) / ((v : ℝ) - 1)) < 1 / ((v : ℝ) - 1) ∧
    0 < Real.log ((v : ℝ) / ((v : ℝ) - 1)) ∧
    Real.log ((v : ℝ) / ((v : ℝ) - 1)) < 1 := by
  have hv0 : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hv1 : (0 : ℝ) < (v : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  have hge : 1 / (v : ℝ) ≤ Real.log ((v : ℝ) / ((v : ℝ) - 1)) := by
    have h := log_div_ge_sub_div hv0 hv1
    have h1 : ((v : ℝ) - ((v : ℝ) - 1)) / (v : ℝ) = 1 / (v : ℝ) := by ring
    rwa [h1] at h
  have hne1 : (v : ℝ) / ((v : ℝ) - 1) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hv1.ne'] at h; linarith
  have hlt : Real.log ((v : ℝ) / ((v : ℝ) - 1)) < 1 / ((v : ℝ) - 1) := by
    have h := Real.log_lt_sub_one_of_pos (div_pos hv0 hv1) hne1
    have h1 : (v : ℝ) / ((v : ℝ) - 1) - 1 = 1 / ((v : ℝ) - 1) := by field_simp; ring
    rwa [h1] at h
  have hpos : 0 < Real.log ((v : ℝ) / ((v : ℝ) - 1)) := lt_of_lt_of_le (by positivity) hge
  have hle2 : (v : ℝ) / ((v : ℝ) - 1) ≤ 2 := by
    rw [div_le_iff₀ hv1]
    have : (2 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
    linarith
  have hlt1 : Real.log ((v : ℝ) / ((v : ℝ) - 1)) < 1 := by
    have h1 : Real.log ((v : ℝ) / ((v : ℝ) - 1)) ≤ Real.log 2 :=
      Real.log_le_log (div_pos hv0 hv1) hle2
    have h2 : Real.log (2 : ℝ) < 1 := by
      have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    linarith
  exact ⟨hge, hlt, hpos, hlt1⟩

/-- Helper verifying all hypotheses of `abstract_theorem_U` / `abstract_theorem_U_skip`
for `y i = Real.log (v i / (v i - 1))` and `R0 = Real.log (A / B)`. -/
private lemma euler_log_setup {v : ℕ → ℕ} {m A B : ℕ}
    (_hm : 1 ≤ m) (hB : 1 ≤ B) (hBA : B < A)
    (hv2 : ∀ i < m, 2 ≤ v i)
    (hmono : ∀ i j, i ≤ j → j < m → v i ≤ v j)
    (hpref : ∀ j < m, B * ∏ i ∈ Finset.range j, v i < A * ∏ i ∈ Finset.range j, (v i - 1))
    (hcross : A * ∏ i ∈ Finset.range m, (v i - 1) < B * ∏ i ∈ Finset.range m, v i) :
    let y : ℕ → ℝ := fun i => Real.log ((v i : ℝ) / ((v i : ℝ) - 1))
    let R0 : ℝ := Real.log ((A : ℝ) / (B : ℝ))
    1 ≤ (A : ℝ) ∧ 1 / (A : ℝ) ≤ R0 ∧ R0 ≤ (A : ℝ) ∧
    (∀ i < m, 0 < y i) ∧ (∀ i < m, y i < 1) ∧
    (∀ i j, i ≤ j → j < m → y j ≤ y i) ∧
    (R0 < ∑ i ∈ Finset.range m, y i) ∧
    (∀ j, 1 ≤ j → j < m → (∏ i ∈ Finset.range j, y i) / (A : ℝ) ≤ R0 - ∑ i ∈ Finset.range j, y i) := by
  intro y R0
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast (by omega : 1 ≤ A)
  have hApos : (0 : ℝ) < (A : ℝ) := by linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hR0_lo : 1 / (A : ℝ) ≤ R0 := by
    have h1 := log_div_ge_sub_div hApos hBpos
    have h2 : (1 : ℝ) ≤ (A : ℝ) - (B : ℝ) := by
      have : B + 1 ≤ A := hBA
      have hcast : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast this
      linarith
    calc 1 / (A : ℝ) ≤ ((A : ℝ) - (B : ℝ)) / (A : ℝ) := div_le_div_of_nonneg_right h2 hApos.le
      _ ≤ R0 := h1
  have hR0_hi : R0 ≤ (A : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hApos hBpos)
    have h2 : (A : ℝ) / (B : ℝ) ≤ (A : ℝ) := by
      rw [div_le_iff₀ hBpos]
      have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      nlinarith
    linarith
  have hy0 : ∀ i < m, 0 < y i := fun i hi => (log_euler_bounds (hv2 i hi)).2.2.1
  have hy1 : ∀ i < m, y i < 1 := fun i hi => (log_euler_bounds (hv2 i hi)).2.2.2
  have hanti : ∀ i j, i ≤ j → j < m → y j ≤ y i := by
    intro i j hij hj
    have hvi : 2 ≤ v i := hv2 i (by omega)
    have hvj : 2 ≤ v j := hv2 j hj
    have hle : (v i : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hmono i j hij hj
    have hi1 : (0 : ℝ) < (v i : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hvi
      linarith
    have hj1 : (0 : ℝ) < (v j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (v j : ℝ) := by exact_mod_cast hvj
      linarith
    apply Real.log_le_log (div_pos (by linarith) hj1)
    rw [div_le_div_iff₀ hj1 hi1]; nlinarith
  have hsum_eq : ∀ j ≤ m, ∑ i ∈ Finset.range j, y i =
      Real.log (((∏ i ∈ Finset.range j, v i : ℕ) : ℝ) / ((∏ i ∈ Finset.range j, (v i - 1) : ℕ) : ℝ)) := by
    intro j hj
    have h1 : ∀ i ∈ Finset.range j, ((v i : ℝ) / ((v i : ℝ) - 1)) ≠ 0 := by
      intro i hi
      have hvi := hv2 i (by have := Finset.mem_range.1 hi; omega)
      have h0 : (0 : ℝ) < (v i : ℝ) := by exact_mod_cast (by omega : 0 < v i)
      have h1' : (0 : ℝ) < (v i : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (v i : ℝ) := by exact_mod_cast hvi
        linarith
      exact (div_pos h0 h1').ne'
    rw [← Real.log_prod h1, Finset.prod_div_distrib]
    congr 1; congr 1
    · simp
    · simp only [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have hvi := hv2 i (by have := Finset.mem_range.1 hi; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ v i), Nat.cast_one]
  have hsum : R0 < ∑ i ∈ Finset.range m, y i := by
    rw [hsum_eq m le_rfl]
    have hXm_pos : (0 : ℝ) < ((∏ i ∈ Finset.range m, v i : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by have := hv2 i (Finset.mem_range.1 hi); omega
    have hYm_pos : (0 : ℝ) < ((∏ i ∈ Finset.range m, (v i - 1) : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by have := hv2 i (Finset.mem_range.1 hi); omega
    apply Real.log_lt_log (div_pos hApos hBpos)
    rw [div_lt_div_iff₀ hBpos hYm_pos, mul_comm ((∏ i ∈ Finset.range m, v i : ℕ) : ℝ)]
    exact_mod_cast hcross
  have hliouv : ∀ j, 1 ≤ j → j < m →
      (∏ i ∈ Finset.range j, y i) / (A : ℝ) ≤ R0 - ∑ i ∈ Finset.range j, y i := by
    intro j hj1 hjm
    rw [hsum_eq j (by omega)]
    set Xj : ℕ := ∏ i ∈ Finset.range j, v i
    set Yj : ℕ := ∏ i ∈ Finset.range j, (v i - 1)
    have hXj_pos : (0 : ℝ) < (Xj : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by
        have := hv2 i (by have := Finset.mem_range.1 hi; omega); omega
    have hYj_pos : (0 : ℝ) < (Yj : ℝ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by
        have := hv2 i (by have := Finset.mem_range.1 hi; omega); omega
    have hlog_sub : R0 - Real.log ((Xj : ℝ) / (Yj : ℝ)) =
        Real.log (((A : ℝ) * (Yj : ℝ)) / ((B : ℝ) * (Xj : ℝ))) := by
      dsimp only [R0]
      rw [← Real.log_div (div_pos hApos hBpos).ne' (div_pos hXj_pos hYj_pos).ne']
      congr 1; field_simp
    rw [hlog_sub]
    have hgap : (1 : ℝ) ≤ (A : ℝ) * (Yj : ℝ) - (B : ℝ) * (Xj : ℝ) := by
      have hlt := hpref j hjm
      have : B * Xj + 1 ≤ A * Yj := hlt
      have hcast : (B : ℝ) * (Xj : ℝ) + 1 ≤ (A : ℝ) * (Yj : ℝ) := by exact_mod_cast this
      linarith
    have hlog_ge : 1 / ((A : ℝ) * (Yj : ℝ)) ≤ Real.log (((A : ℝ) * (Yj : ℝ)) / ((B : ℝ) * (Xj : ℝ))) := by
      calc 1 / ((A : ℝ) * (Yj : ℝ))
          ≤ ((A : ℝ) * (Yj : ℝ) - (B : ℝ) * (Xj : ℝ)) / ((A : ℝ) * (Yj : ℝ)) :=
            div_le_div_of_nonneg_right hgap (by positivity)
        _ ≤ Real.log (((A : ℝ) * (Yj : ℝ)) / ((B : ℝ) * (Xj : ℝ))) :=
            log_div_ge_sub_div (by positivity) (by positivity)
    have hprod_le : ∏ i ∈ Finset.range j, y i ≤ 1 / (Yj : ℝ) := by
      have h1 : ∏ i ∈ Finset.range j, y i ≤ ∏ i ∈ Finset.range j, (1 / ((v i : ℝ) - 1)) := by
        apply Finset.prod_le_prod (fun i hi => (hy0 i (by have := Finset.mem_range.1 hi; omega)).le)
        intro i hi
        exact (log_euler_bounds (hv2 i (by have := Finset.mem_range.1 hi; omega))).2.1.le
      refine h1.trans_eq ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      dsimp only [Yj]; rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have hvi := hv2 i (by have := Finset.mem_range.1 hi; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ v i), Nat.cast_one]
    calc (∏ i ∈ Finset.range j, y i) / (A : ℝ)
        ≤ (1 / (Yj : ℝ)) / (A : ℝ) := div_le_div_of_nonneg_right hprod_le hApos.le
      _ = 1 / ((A : ℝ) * (Yj : ℝ)) := by ring
      _ ≤ Real.log (((A : ℝ) * (Yj : ℝ)) / ((B : ℝ) * (Xj : ℝ))) := hlog_ge
  exact ⟨hA1, hR0_lo, hR0_hi, hy0, hy1, hanti, hsum, hliouv⟩

/-- **Universal Euler-Product Prefix Bound (Theorem U applied to integer sequences)**:
For any increasing sequence `2 ≤ v 0 ≤ ... ≤ v (m-1)` crossing `A / B` at index `m ≥ 1`,
`∏_{i < m} (v i - 1) < (1 / A) * (8 * A / Real.log (A / B)) ^ (2 ^ (m - 1))`. -/
theorem euler_prefix_bound {v : ℕ → ℕ} {m A B : ℕ}
    (hm : 1 ≤ m) (hB : 1 ≤ B) (hBA : B < A)
    (hv2 : ∀ i < m, 2 ≤ v i)
    (hmono : ∀ i j, i ≤ j → j < m → v i ≤ v j)
    (hpref : ∀ j < m, B * ∏ i ∈ Finset.range j, v i < A * ∏ i ∈ Finset.range j, (v i - 1))
    (hcross : A * ∏ i ∈ Finset.range m, (v i - 1) < B * ∏ i ∈ Finset.range m, v i) :
    ((∏ i ∈ Finset.range m, (v i - 1) : ℕ) : ℝ) <
      (1 / (A : ℝ)) * (8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ))) ^ (2 ^ (m - 1)) := by
  obtain ⟨hA1, hR0_lo, hR0_hi, hy0, hy1, hanti, hsum, hliouv⟩ :=
    euler_log_setup hm hB hBA hv2 hmono hpref hcross
  have hApos : (0 : ℝ) < (A : ℝ) := by linarith
  have hR0 : 0 < Real.log ((A : ℝ) / (B : ℝ)) := lt_of_lt_of_le (by positivity) hR0_lo
  have hU := abstract_theorem_U m hm (fun i => Real.log ((v i : ℝ) / ((v i : ℝ) - 1)))
    (A : ℝ) (Real.log ((A : ℝ) / (B : ℝ))) hA1 hR0 hR0_hi hy0 hy1 hanti hsum hliouv
  set Ym : ℕ := ∏ i ∈ Finset.range m, (v i - 1)
  have hYm_pos : (0 : ℝ) < (Ym : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i hi => by have := hv2 i (Finset.mem_range.1 hi); omega
  have hprod_lt : ∏ i ∈ Finset.range m, Real.log ((v i : ℝ) / ((v i : ℝ) - 1)) < 1 / (Ym : ℝ) := by
    have hlt : ∏ i ∈ Finset.range m, Real.log ((v i : ℝ) / ((v i : ℝ) - 1)) <
        ∏ i ∈ Finset.range m, (1 / ((v i : ℝ) - 1)) :=
      Finset.prod_lt_prod_of_nonempty
        (fun i hi => hy0 i (Finset.mem_range.1 hi))
        (fun i hi => (log_euler_bounds (hv2 i (Finset.mem_range.1 hi))).2.1)
        (Finset.nonempty_range_iff.2 (by omega))
    refine hlt.trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1; dsimp only [Ym]; rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hvi := hv2 i (Finset.mem_range.1 hi)
    rw [Nat.cast_sub (by omega : 1 ≤ v i), Nat.cast_one]
  have hlt2 : (A : ℝ) * (Real.log ((A : ℝ) / (B : ℝ)) / (8 * (A : ℝ))) ^ (2 ^ (m - 1)) < 1 / (Ym : ℝ) :=
    lt_of_le_of_lt hU hprod_lt
  rw [lt_div_iff₀ hYm_pos] at hlt2
  have hpos_lhs : 0 < (A : ℝ) * (Real.log ((A : ℝ) / (B : ℝ)) / (8 * (A : ℝ))) ^ (2 ^ (m - 1)) := by
    positivity
  have hYm_lt : (Ym : ℝ) < 1 / ((A : ℝ) * (Real.log ((A : ℝ) / (B : ℝ)) / (8 * (A : ℝ))) ^ (2 ^ (m - 1))) := by
    rw [lt_div_iff₀ hpos_lhs]; linarith
  refine hYm_lt.trans_eq ?_
  rw [div_pow, div_pow]
  field_simp

/-- **Universal Skipped-Term Euler-Product Bound (Theorem U-skip applied to integer sequences)**:
For `m ≥ 3` and `k < m - 1`,
`∏_{i ∈ (range (m-1)).erase k} (v i - 1) < (1 / A) * (v k)^(2^(m-2-k) - 1) * (16 * A^2)^(2^(m-3))`. -/
theorem euler_prefix_skip_bound {v : ℕ → ℕ} {m k A B : ℕ}
    (hm : 3 ≤ m) (hk : k < m - 1) (hB : 1 ≤ B) (hBA : B < A)
    (hv2 : ∀ i < m, 2 ≤ v i)
    (hmono : ∀ i j, i ≤ j → j < m → v i ≤ v j)
    (hpref : ∀ j < m, B * ∏ i ∈ Finset.range j, v i < A * ∏ i ∈ Finset.range j, (v i - 1))
    (hcross : A * ∏ i ∈ Finset.range m, (v i - 1) < B * ∏ i ∈ Finset.range m, v i) :
    ((∏ i ∈ (Finset.range (m - 1)).erase k, (v i - 1) : ℕ) : ℝ) <
      (1 / (A : ℝ)) * (v k : ℝ) ^ (2 ^ (m - 2 - k) - 1) * (16 * (A : ℝ) ^ 2) ^ (2 ^ (m - 3)) := by
  obtain ⟨hA1, hR0_lo, hR0_hi, hy0, hy1, hanti, hsum, hliouv⟩ :=
    euler_log_setup (by omega) hB hBA hv2 hmono hpref hcross
  have hApos : (0 : ℝ) < (A : ℝ) := by linarith
  have hvk2 : 2 ≤ v k := hv2 k (by omega)
  have hvk_pos : (0 : ℝ) < (v k : ℝ) := by exact_mod_cast (by omega : 0 < v k)
  have hU := abstract_theorem_U_skip m hm k hk
    (fun i => Real.log ((v i : ℝ) / ((v i : ℝ) - 1)))
    (A : ℝ) (Real.log ((A : ℝ) / (B : ℝ))) hA1 hR0_lo hR0_hi hy0 hy1 hanti hsum hliouv
  set Y_er : ℕ := ∏ i ∈ (Finset.range (m - 1)).erase k, (v i - 1)
  have hYer_pos : (0 : ℝ) < (Y_er : ℝ) := by
    exact_mod_cast Finset.prod_pos fun i hi => by
      have := hv2 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega); omega
  have hnonempty : ((Finset.range (m - 1)).erase k).Nonempty := by
    have hcard : ((Finset.range (m - 1)).erase k).card = m - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.2 hk), Finset.card_range]; omega
    exact Finset.card_pos.1 (by omega)
  have hprod_lt : ∏ i ∈ (Finset.range (m - 1)).erase k, Real.log ((v i : ℝ) / ((v i : ℝ) - 1)) <
      1 / (Y_er : ℝ) := by
    have hlt := Finset.prod_lt_prod_of_nonempty
      (fun i hi => hy0 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega))
      (fun i hi => (log_euler_bounds (hv2 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega))).2.1)
      hnonempty
    refine hlt.trans_eq ?_
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    congr 1; dsimp only [Y_er]; rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    have hvi := hv2 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega)
    rw [Nat.cast_sub (by omega : 1 ≤ v i), Nat.cast_one]
  -- Lower bound y k^(2^(m-2-k)) / y k = y k^(2^(m-2-k) - 1) ≥ (1 / v k)^(2^(m-2-k) - 1)
  have hyk_ge : 1 / (v k : ℝ) ≤ Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) :=
    (log_euler_bounds hvk2).1
  have hyk_pos : 0 < Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) := (log_euler_bounds hvk2).2.2.1
  have h1e : 1 ≤ 2 ^ (m - 2 - k) := Nat.one_le_pow _ _ (by norm_num)
  have hyk_div : Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) ^ (2 ^ (m - 2 - k)) /
      Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) =
      Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) ^ (2 ^ (m - 2 - k) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1e, pow_succ]
    exact mul_div_cancel_right₀ _ hyk_pos.ne'
  have hyk_pow_ge : (1 / (v k : ℝ)) ^ (2 ^ (m - 2 - k) - 1) ≤
      Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) ^ (2 ^ (m - 2 - k)) /
        Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) := by
    rw [hyk_div]; exact pow_le_pow_left₀ (by positivity) hyk_ge _
  have hlt_comb : (A : ℝ) * (1 / (v k : ℝ)) ^ (2 ^ (m - 2 - k) - 1) *
      (1 / (16 * (A : ℝ) ^ 2)) ^ (2 ^ (m - 3)) < 1 / (Y_er : ℝ) := by
    have hle : (A : ℝ) * (1 / (v k : ℝ)) ^ (2 ^ (m - 2 - k) - 1) *
        (1 / (16 * (A : ℝ) ^ 2)) ^ (2 ^ (m - 3)) ≤
        (A : ℝ) * (Real.log ((v k : ℝ) / ((v k : ℝ) - 1)) ^ (2 ^ (m - 2 - k)) /
          Real.log ((v k : ℝ) / ((v k : ℝ) - 1))) * (1 / (16 * (A : ℝ) ^ 2)) ^ (2 ^ (m - 3)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hyk_pow_ge hApos.le
    exact lt_of_le_of_lt (hle.trans hU) hprod_lt
  rw [lt_div_iff₀ hYer_pos] at hlt_comb
  have hpos_lhs : 0 < (A : ℝ) * (1 / (v k : ℝ)) ^ (2 ^ (m - 2 - k) - 1) *
      (1 / (16 * (A : ℝ) ^ 2)) ^ (2 ^ (m - 3)) := by positivity
  have hYer_lt : (Y_er : ℝ) <
      1 / ((A : ℝ) * (1 / (v k : ℝ)) ^ (2 ^ (m - 2 - k) - 1) *
        (1 / (16 * (A : ℝ) ^ 2)) ^ (2 ^ (m - 3))) := by
    rw [lt_div_iff₀ hpos_lhs]; linarith
  refine hYer_lt.trans_eq ?_
  rw [div_pow, one_pow, div_pow, one_pow]
  field_simp

/-- **Lemma G1 (Global Liouville bound for a single exact component)**:
If `ratio q f = A / B` for prime `q`, `f ≥ 2`, and positive naturals `A, B`, then
`q ^ (f - 1) < 2 * A`. -/
theorem lemma_G1 {q f A B : ℕ} (hq : q.Prime) (hf : 2 ≤ f) (_hA : 0 < A) (hB : 0 < B)
    (heq : ratio q f = (A : ℚ) / (B : ℚ)) :
    q ^ (f - 1) < 2 * A := by
  have h1q_pos : (0 : ℚ) < 1 + (q : ℚ) ^ f := by positivity
  have hB_pos : (0 : ℚ) < (B : ℚ) := by positivity
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hBA : B < A := by
    have h1 : (1 : ℚ) < ratio q f := one_lt_ratio hq (by omega)
    rw [heq, one_lt_div hB_pos] at h1
    exact_mod_cast h1
  unfold ratio at heq
  rw [div_eq_div_iff h1q_pos.ne' hB_pos.ne'] at heq
  have hnat : σ 1 (q ^ f) * B = A * (1 + q ^ f) := by
    have : ((σ 1 (q ^ f) * B : ℕ) : ℚ) = ((A * (1 + q ^ f) : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hgeom_z : ((q : ℤ) - 1) * (σ 1 (q ^ f) : ℤ) = (q : ℤ) ^ (f + 1) - 1 := by
    have h := geom_sum_mul (q : ℤ) (f + 1)
    have hσ : (σ 1 (q ^ f) : ℤ) = ∑ i ∈ Finset.range (f + 1), (q : ℤ) ^ i := by
      rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]; push_cast; rfl
    rw [hσ]; linarith
  have hkey : q ^ f * (B * q - A * (q - 1)) = B + A * (q - 1) := by
    have hz : ((q : ℤ) ^ f) * ((B : ℤ) * q - (A : ℤ) * (q - 1)) = (B : ℤ) + (A : ℤ) * (q - 1) := by
      have h1 : ((q : ℤ) - 1) * (σ 1 (q ^ f) : ℤ) * B = ((q : ℤ) - 1) * (A : ℤ) * (1 + (q : ℤ) ^ f) := by
        have hnat_z : (σ 1 (q ^ f) : ℤ) * B = A * (1 + (q : ℤ) ^ f) := by exact_mod_cast hnat
        calc ((q : ℤ) - 1) * (σ 1 (q ^ f) : ℤ) * B = ((q : ℤ) - 1) * ((σ 1 (q ^ f) : ℤ) * B) := by ring
          _ = ((q : ℤ) - 1) * (A * (1 + (q : ℤ) ^ f)) := by rw [hnat_z]
          _ = ((q : ℤ) - 1) * (A : ℤ) * (1 + (q : ℤ) ^ f) := by ring
      rw [hgeom_z, pow_succ] at h1
      linarith
    have hq2_z : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    have hpos_rhs : (0 : ℤ) < (B : ℤ) + (A : ℤ) * (q - 1) := by
      have hB_z : (0 : ℤ) < B := by exact_mod_cast hB
      have hA_z : (0 : ℤ) ≤ A := Nat.cast_nonneg _
      have hAq : (0 : ℤ) ≤ (A : ℤ) * (q - 1) := mul_nonneg hA_z (by linarith)
      linarith
    have hpos_qf : (0 : ℤ) < (q : ℤ) ^ f := by positivity
    have hpos_L : (0 : ℤ) < (B : ℤ) * q - (A : ℤ) * (q - 1) :=
      pos_of_mul_pos_right (hz.symm ▸ hpos_rhs) hpos_qf.le
    have hge_L : A * (q - 1) ≤ B * q := by
      have : (A : ℤ) * ((q - 1 : ℕ) : ℤ) ≤ (B : ℤ) * q := by
        rw [Nat.cast_sub hq1, Nat.cast_one]; linarith
      exact_mod_cast this
    zify [hq1, hge_L]; exact hz
  have hL_pos : 1 ≤ B * q - A * (q - 1) := by
    by_contra h0
    have hze : B * q - A * (q - 1) = 0 := by omega
    rw [hze, mul_zero] at hkey
    have : 0 < B + A * (q - 1) := by omega
    omega
  have hqf_le : q ^ f ≤ B + A * (q - 1) := by
    calc q ^ f = q ^ f * 1 := (mul_one _).symm
      _ ≤ q ^ f * (B * q - A * (q - 1)) := Nat.mul_le_mul_left _ hL_pos
      _ = B + A * (q - 1) := hkey
  have hlt : q ^ f < 2 * A * q := by
    have hq2 := hq.two_le
    calc q ^ f ≤ B + A * (q - 1) := hqf_le
      _ < A + A * (q - 1) := by omega
      _ = A * q := by zify [hq1]; ring
      _ < 2 * A * q := by nlinarith
  have hqf_split : q ^ f = q ^ (f - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hqf_split] at hlt
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- **Lemma NM (Near-Miss Elimination for Exact + Euler Pair)**:
Let `q, s` be distinct primes, `f ≥ 2`, and `A, B > 0` naturals such that
`ratio q f * (s / (s - 1)) = A / B`. Then `q ^ (f - 2) < 3 * A * B`. -/
theorem lemma_NM {q s f A B : ℕ} (hq : q.Prime) (hs : s.Prime) (hqs : q ≠ s)
    (hf : 2 ≤ f) (hA : 0 < A) (hB : 0 < B)
    (heq : ratio q f * ((s : ℚ) / ((s : ℚ) - 1)) = (A : ℚ) / (B : ℚ)) :
    q ^ (f - 2) < 3 * A * B := by
  -- Reduce A/B by d = gcd(A, B)
  set d := Nat.gcd A B
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left B hA
  set A' := A / d
  set B' := B / d
  have hA'_le : A' ≤ A := Nat.div_le_self A d
  have hB'_le : B' ≤ B := Nat.div_le_self B d
  have hA'_pos : 0 < A' := Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left A B)) hd_pos
  have hB'_pos : 0 < B' := Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right A B)) hd_pos
  have hcopAB : A'.Coprime B' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hAB_eq : (A : ℚ) / (B : ℚ) = (A' : ℚ) / (B' : ℚ) := by
    have hAd : A' * d = A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
    have hBd : B' * d = B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
    have hdq : (d : ℚ) ≠ 0 := by positivity
    rw [← hAd, ← hBd]; push_cast; field_simp
  rw [hAB_eq] at heq
  -- Clear denominators to get B' * σ(q^f) * s = A' * (1 + q^f) * (s - 1)
  have hq1 : 1 ≤ q := hq.one_lt.le
  have hs1 : 1 ≤ s := hs.one_lt.le
  have hs2 : 2 ≤ s := hs.two_le
  have hnat : B' * σ 1 (q ^ f) * s = A' * (1 + q ^ f) * (s - 1) := by
    unfold ratio at heq
    have h1q : (1 + (q : ℚ) ^ f) ≠ 0 := by positivity
    have hs1q : ((s : ℚ) - 1) ≠ 0 := by
      have : (2 : ℚ) ≤ s := by exact_mod_cast hs2
      linarith
    have hB'q : (B' : ℚ) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1q hs1q) hB'q] at heq
    have hsub : ((s - 1 : ℕ) : ℚ) = (s : ℚ) - 1 := by rw [Nat.cast_sub hs1, Nat.cast_one]
    have heq' : ((B' * σ 1 (q ^ f) * s : ℕ) : ℚ) = ((A' * (1 + q ^ f) * (s - 1) : ℕ) : ℚ) := by
      push_cast; rw [hsub]; linarith
    exact_mod_cast heq'
  -- Set g = gcd(A' * (1 + q^f), B' * σ(q^f))
  set uq := 1 + q ^ f
  set σq := σ 1 (q ^ f)
  set g := Nat.gcd (A' * uq) (B' * σq)
  have hσq_pos : 0 < σq := by
    dsimp only [σq]; rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (q ^ f).divisors := Nat.one_mem_divisors.2 (pow_ne_zero f hq.ne_zero)
    have hle : 1 ^ 1 ≤ ∑ x ∈ (q ^ f).divisors, x ^ 1 :=
      Finset.single_le_sum (f := fun x => x ^ 1) (fun _ _ => Nat.zero_le _) h1
    omega
  have huq_pos : 0 < uq := by dsimp only [uq]; positivity
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hA'_pos huq_pos)
  -- Since s and s - 1 are coprime, A'*uq / g = s and B'*σq / g = s - 1!
  have hcop_s : s.Coprime (s - 1) := by
    have : s = (s - 1) + 1 := by omega
    rw [this]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
  have hcop_div : (A' * uq / g).Coprime (B' * σq / g) := Nat.coprime_div_gcd_div_gcd hg_pos
  have hmul_div : (B' * σq / g) * s = (A' * uq / g) * (s - 1) := by
    have h1 : (A' * uq / g) * g = A' * uq := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    have h2 : (B' * σq / g) * g = B' * σq := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    apply Nat.eq_of_mul_eq_mul_right hg_pos
    calc (B' * σq / g) * s * g = ((B' * σq / g) * g) * s := by ring
      _ = B' * σq * s := by rw [h2]
      _ = A' * uq * (s - 1) := hnat
      _ = ((A' * uq / g) * g) * (s - 1) := by rw [h1]
      _ = (A' * uq / g) * (s - 1) * g := by ring
  have hs_eq : A' * uq / g = s := by
    have hd1 : A' * uq / g ∣ s := hcop_div.dvd_of_dvd_mul_left ⟨s - 1, by linarith⟩
    have hd2 : s ∣ A' * uq / g := hcop_s.dvd_of_dvd_mul_right ⟨B' * σq / g, by linarith⟩
    exact Nat.dvd_antisymm hd1 hd2
  have hs1_eq : B' * σq / g = s - 1 := by
    have hd1 : B' * σq / g ∣ s - 1 := hcop_div.symm.dvd_of_dvd_mul_left ⟨s, by linarith⟩
    have hd2 : s - 1 ∣ B' * σq / g := hcop_s.symm.dvd_of_dvd_mul_right ⟨A' * uq / g, by linarith⟩
    exact Nat.dvd_antisymm hd1 hd2
  have hAuq : A' * uq = g * s := by
    rw [← hs_eq, mul_comm g]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have hBσq : B' * σq = g * (s - 1) := by
    rw [← hs1_eq, mul_comm g]; exact (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  -- Key identity: A'*uq - B'*σq = g
  have hdiff_z : (A' : ℤ) * uq - (B' : ℤ) * σq = g := by
    have h1 : (A' : ℤ) * uq = g * s := by exact_mod_cast hAuq
    have h2 : (B' : ℤ) * σq = g * (s - 1) := by
      have h : ((B' * σq : ℕ) : ℤ) = ((g * (s - 1) : ℕ) : ℤ) := by exact_mod_cast hBσq
      push_cast [hs1] at h; exact h
    linarith
  -- Geometric sum identity in ℤ: (q - 1) * σq = q^(f+1) - 1
  have hgeom_z : ((q : ℤ) - 1) * σq = (q : ℤ) ^ (f + 1) - 1 := by
    have h := geom_sum_mul (q : ℤ) (f + 1)
    have hσ : (σq : ℤ) = ∑ i ∈ Finset.range (f + 1), (q : ℤ) ^ i := by
      dsimp only [σq]; rw [ArithmeticFunction.sigma_one_apply_prime_pow hq]; push_cast; rfl
    rw [hσ]; linarith
  -- Rearranged key identity: q^f * (B'*q - A'*(q-1)) = A'*(q-1) + B' - g*(q-1)
  have hmain_z : (q : ℤ) ^ f * ((B' : ℤ) * q - (A' : ℤ) * (q - 1)) =
      (A' : ℤ) * (q - 1) + (B' : ℤ) - (g : ℤ) * (q - 1) := by
    have h1 : ((q : ℤ) - 1) * ((A' : ℤ) * uq - (B' : ℤ) * σq) = (g : ℤ) * (q - 1) := by
      rw [hdiff_z]; ring
    have huq_z : (uq : ℤ) = 1 + (q : ℤ) ^ f := by dsimp only [uq]; push_cast; rfl
    rw [mul_sub, show ((q : ℤ) - 1) * ((B' : ℤ) * σq) = (B' : ℤ) * (((q : ℤ) - 1) * σq) by ring,
      hgeom_z, huq_z, pow_succ] at h1
    linarith
  -- Show L := B'*q - A'*(q-1) ≠ 0
  have hL_ne : (B' : ℤ) * q - (A' : ℤ) * (q - 1) ≠ 0 := by
    intro hL0
    have hABq : B' * q = A' * (q - 1) := by
      have : (B' : ℤ) * q = (A' : ℤ) * (q - 1) := by linarith
      zify [hq1]; exact this
    have hcop_q : q.Coprime (q - 1) := by
      have : q = (q - 1) + 1 := by omega
      rw [this]; exact Nat.coprime_self_add_left.2 (Nat.coprime_one_left _)
    have hA'q : A' = q := by
      have hd1 : A' ∣ q := hcopAB.dvd_of_dvd_mul_left ⟨q - 1, by linarith⟩
      have hd2 : q ∣ A' := hcop_q.dvd_of_dvd_mul_right ⟨B', by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    have hB'q : B' = q - 1 := by
      have hd1 : B' ∣ q - 1 := hcopAB.symm.dvd_of_dvd_mul_left ⟨q, by linarith⟩
      have hd2 : q - 1 ∣ B' := hcop_q.symm.dvd_of_dvd_mul_right ⟨A', by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    -- Then g*(q-1) = A'*(q-1) + B' = (q-1)*(q+1) ⇒ g = q+1, so s*(q+1) = A'*uq = q*(1+q^f)
    rw [hL0, mul_zero] at hmain_z
    have hg_eq : g = q + 1 := by
      have h1 : (g : ℤ) * ((q : ℤ) - 1) = ((q : ℤ) + 1) * ((q : ℤ) - 1) := by
        rw [hA'q, hB'q] at hmain_z; push_cast [hq1] at hmain_z; linarith
      have hq1_ne : (q : ℤ) - 1 ≠ 0 := by
        have : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
        linarith
      have : (g : ℤ) = (q : ℤ) + 1 := mul_right_cancel₀ hq1_ne h1
      exact_mod_cast this
    have hsq : (q + 1) * s = q * uq := by rw [← hg_eq, ← hAuq, hA'q]
    have hq_dvd : q ∣ (q + 1) * s := ⟨uq, hsq⟩
    rcases hq.dvd_mul.1 hq_dvd with hq_q1 | hq_s
    · have : q ∣ 1 := (Nat.dvd_add_right (dvd_refl q)).1 hq_q1
      exact hq.not_dvd_one this
    · exact hqs ((Nat.prime_dvd_prime_iff_eq hq hs).1 hq_s)
  -- Bound g ≤ A' * B' * (q + 1)
  have hg_dvd : g ∣ A' * B' * (q + 1) := by
    have hgcd_q1 : Nat.gcd uq σq ∣ q + 1 := by
      -- q * uq = (q - 1) * σq + (q + 1)
      have hid : q * uq = (q - 1) * σq + (q + 1) := by
        zify [hq1]; rw [hgeom_z]; dsimp only [uq]; push_cast; rw [pow_succ]; ring
      have hd1 : Nat.gcd uq σq ∣ q * uq := dvd_mul_of_dvd_right (Nat.gcd_dvd_left uq σq) q
      have hd2 : Nat.gcd uq σq ∣ (q - 1) * σq := dvd_mul_of_dvd_right (Nat.gcd_dvd_right uq σq) (q - 1)
      rw [hid] at hd1
      exact (Nat.dvd_add_right hd2).1 hd1
    have hg_le_mul : g ∣ A' * B' * Nat.gcd uq σq := by
      have h1 : g ∣ A' * B' * uq := by
        have := dvd_mul_of_dvd_right (Nat.gcd_dvd_left (A' * uq) (B' * σq)) B'
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have h2 : g ∣ A' * B' * σq := by
        have := dvd_mul_of_dvd_right (Nat.gcd_dvd_right (A' * uq) (B' * σq)) A'
        simpa [mul_assoc, mul_left_comm, mul_comm] using this
      have h3 := Nat.dvd_gcd h1 h2
      rwa [Nat.gcd_mul_left] at h3
    exact hg_le_mul.trans (Nat.mul_dvd_mul_left (A' * B') hgcd_q1)
  have hg_le : g ≤ A' * B' * (q + 1) :=
    Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hA'_pos hB'_pos) (by omega)) hg_dvd
  -- Combine |L| ≥ 1 with |RHS| ≤ A'*(q-1) + B' + g*(q-1) < 3*A'*B'*q^2
  have hqf_le : (q : ℤ) ^ f ≤ (A' : ℤ) * (q - 1) + (B' : ℤ) + (g : ℤ) * (q - 1) := by
    have habsL : (1 : ℤ) ≤ |(B' : ℤ) * q - (A' : ℤ) * (q - 1)| := Int.one_le_abs hL_ne
    have hqf_pos : (0 : ℤ) ≤ (q : ℤ) ^ f := by positivity
    have h1 : (q : ℤ) ^ f ≤ |(q : ℤ) ^ f * ((B' : ℤ) * q - (A' : ℤ) * (q - 1))| := by
      rw [abs_mul, abs_of_nonneg hqf_pos]
      exact le_mul_of_one_le_right hqf_pos habsL
    rw [hmain_z] at h1
    have hq2_z : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    have hpos1 : (0 : ℤ) ≤ (A' : ℤ) * (q - 1) + (B' : ℤ) :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hq2_z])) (Nat.cast_nonneg _)
    have hpos2 : (0 : ℤ) ≤ (g : ℤ) * (q - 1) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith only [hq2_z])
    have habs_sub : |((A' : ℤ) * (q - 1) + (B' : ℤ)) - (g : ℤ) * (q - 1)| ≤
        ((A' : ℤ) * (q - 1) + (B' : ℤ)) + (g : ℤ) * (q - 1) := by
      rw [abs_le]; constructor <;> linarith only [hpos1, hpos2]
    exact h1.trans habs_sub
  have hlt_z : (q : ℤ) ^ f < 3 * (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 := by
    have hg_z : (g : ℤ) ≤ (A' : ℤ) * (B' : ℤ) * (q + 1) := by exact_mod_cast hg_le
    have hq2_z : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
    have hA'_z : (1 : ℤ) ≤ A' := by exact_mod_cast hA'_pos
    have hB'_z : (1 : ℤ) ≤ B' := by exact_mod_cast hB'_pos
    have hAB_pos : (1 : ℤ) ≤ (A' : ℤ) * (B' : ℤ) :=
      one_le_mul_of_one_le_of_one_le hA'_z hB'_z
    have hmul_g : (g : ℤ) * (q - 1) ≤ (A' : ℤ) * (B' : ℤ) * ((q : ℤ) ^ 2 - 1) := by
      calc (g : ℤ) * (q - 1) ≤ ((A' : ℤ) * (B' : ℤ) * (q + 1)) * (q - 1) :=
            mul_le_mul_of_nonneg_right hg_z (by linarith only [hq2_z])
        _ = (A' : ℤ) * (B' : ℤ) * ((q : ℤ) ^ 2 - 1) := by ring
    have hAB_ge_A : (A' : ℤ) ≤ (A' : ℤ) * (B' : ℤ) :=
      le_mul_of_one_le_right (by linarith only [hA'_z]) hB'_z
    have hAB_ge_B : (B' : ℤ) ≤ (A' : ℤ) * (B' : ℤ) :=
      le_mul_of_one_le_left (by linarith only [hB'_z]) hA'_z
    have hq2_ge4 : (4 : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (2 : ℤ) * 2 ≤ (q : ℤ) * q :=
        mul_le_mul hq2_z hq2_z (by norm_num) (by linarith only [hq2_z])
      linarith only [this, sq (q : ℤ)]
    have hq_le_q2 : (q : ℤ) ≤ (q : ℤ) ^ 2 := by
      have : (q : ℤ) * 1 ≤ (q : ℤ) * q :=
        mul_le_mul_of_nonneg_left (by linarith only [hq2_z]) (by linarith only [hq2_z])
      linarith only [this, sq (q : ℤ)]
    have hAq : (A' : ℤ) * (q - 1) ≤ (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 := by
      calc (A' : ℤ) * (q - 1) ≤ (A' : ℤ) * (B' : ℤ) * (q - 1) :=
            mul_le_mul_of_nonneg_right hAB_ge_A (by linarith only [hq2_z])
        _ ≤ (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 :=
            mul_le_mul_of_nonneg_left (by linarith only [hq_le_q2]) (by linarith only [hAB_pos])
    have hB_lt : (B' : ℤ) < (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 := by
      have h1 : (A' : ℤ) * (B' : ℤ) * 1 < (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 :=
        mul_lt_mul_of_pos_left (by linarith only [hq2_ge4]) (by linarith only [hAB_pos])
      linarith only [hAB_ge_B, h1]
    have hsum_lt : (A' : ℤ) * (q - 1) + (B' : ℤ) + (g : ℤ) * (q - 1) <
        3 * (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 := by
      have h1 : (A' : ℤ) * (B' : ℤ) * ((q : ℤ) ^ 2 - 1) < (A' : ℤ) * (B' : ℤ) * (q : ℤ) ^ 2 :=
        mul_lt_mul_of_pos_left (by norm_num) (by linarith only [hAB_pos])
      linarith only [hAq, hB_lt, hmul_g, h1]
    exact lt_of_le_of_lt hqf_le hsum_lt
  have hlt_nat : q ^ f < 3 * A * B * q ^ 2 := by
    have h1 : q ^ f < 3 * A' * B' * q ^ 2 := by exact_mod_cast hlt_z
    have h2 : 3 * A' * B' * q ^ 2 ≤ 3 * A * B * q ^ 2 := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul (Nat.mul_le_mul_left 3 hA'_le) hB'_le
    exact Nat.lt_of_lt_of_le h1 h2
  have hqf_split : q ^ f = q ^ (f - 2) * q ^ 2 := by
    rw [← pow_add, Nat.sub_add_cancel hf]
  rw [hqf_split] at hlt_nat
  exact Nat.lt_of_mul_lt_mul_right hlt_nat

/-! ### Section 4: Two-Stage Nested Crossing-Index and Uniform-in-K Impossibility for T = 100/91 -/

private lemma euler_prod_eq_div (U : Finset ℕ) (hU : ∀ u ∈ U, 2 ≤ u) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) =
      ((∏ u ∈ U, u : ℕ) : ℚ) / ((∏ u ∈ U, (u - 1) : ℕ) : ℚ) := by
  rw [Finset.prod_div_distrib]
  congr 1
  · simp
  · rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro u hu
    have hu1 : 1 ≤ u := by have := hU u hu; omega
    rw [Nat.cast_sub hu1, Nat.cast_one]

private lemma euler_prod_pos (U : Finset ℕ) (hU : ∀ u ∈ U, 2 ≤ u) :
    0 < ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) := by
  apply Finset.prod_pos
  intro u hu
  have hu2 : (2 : ℚ) ≤ u := by exact_mod_cast hU u hu
  exact div_pos (by linarith) (by linarith)

private lemma euler_prod_ge_one (U : Finset ℕ) (hU : ∀ u ∈ U, 2 ≤ u) :
    1 ≤ ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) := by
  apply Finset.one_le_prod
  intro u hu
  have hu2 : (2 : ℚ) ≤ u := by exact_mod_cast hU u hu
  rw [one_le_div (by linarith)]; linarith

private lemma euler_prod_gt_one {U : Finset ℕ} (hUne : U.Nonempty) (hU : ∀ u ∈ U, 2 ≤ u) :
    1 < ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) := by
  obtain ⟨u0, hu0⟩ := hUne
  rw [← Finset.mul_prod_erase U _ hu0]
  have hu02 : (2 : ℚ) ≤ u0 := by exact_mod_cast hU u0 hu0
  have h1 : (1 : ℚ) < (u0 : ℚ) / ((u0 : ℚ) - 1) := by
    rw [one_lt_div (by linarith)]; linarith
  have h2 : (1 : ℚ) ≤ ∏ u ∈ U.erase u0, ((u : ℚ) / ((u : ℚ) - 1)) :=
    euler_prod_ge_one _ fun u hu => hU u (Finset.mem_of_mem_erase hu)
  nlinarith

private lemma euler_prod_mono_subset {U V : Finset ℕ} (hUV : U ⊆ V) (hV : ∀ v ∈ V, 2 ≤ v) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) ≤ ∏ v ∈ V, ((v : ℚ) / ((v : ℚ) - 1)) := by
  rw [← Finset.prod_sdiff hUV]
  have h1 : 1 ≤ ∏ v ∈ V \ U, ((v : ℚ) / ((v : ℚ) - 1)) :=
    euler_prod_ge_one _ fun v hv => hV v (Finset.mem_sdiff.1 hv).1
  have hpos : 0 < ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) :=
    euler_prod_pos _ fun u hu => hV u (hUV hu)
  exact le_mul_of_one_le_left hpos.le h1

private lemma euler_prod_le_13_12 (U : Finset ℕ) (hU : ∀ u ∈ U, 13 ≤ u) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) ≤ ((13 : ℚ) / 12) ^ U.card := by
  calc ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1))
      ≤ ∏ _u ∈ U, ((13 : ℚ) / 12) := by
        apply Finset.prod_le_prod
        · intro u hu
          have hu13 : (13 : ℚ) ≤ u := by exact_mod_cast hU u hu
          exact (div_pos (by linarith) (by linarith)).le
        · intro u hu
          have hu13 : (13 : ℚ) ≤ u := by exact_mod_cast hU u hu
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
    _ = ((13 : ℚ) / 12) ^ U.card := by rw [Finset.prod_const]

private lemma euler_prod_real_le_13_12 (U : Finset ℕ) (hU : ∀ u ∈ U, 13 ≤ u) :
    ((∏ u ∈ U, u : ℕ) : ℝ) ≤ ((13 : ℝ) / 12) ^ U.card * ((∏ u ∈ U, (u - 1) : ℕ) : ℝ) := by
  have hq := euler_prod_le_13_12 U hU
  rw [euler_prod_eq_div U (fun u hu => by have := hU u hu; omega)] at hq
  have hden : (0 : ℚ) < ((∏ u ∈ U, (u - 1) : ℕ) : ℚ) := by
    exact_mod_cast Finset.prod_pos fun u hu => by have := hU u hu; omega
  rw [div_le_iff₀ hden] at hq
  have hr : (((∏ u ∈ U, u : ℕ) : ℚ) : ℝ) ≤
      ((((13 : ℚ) / 12) ^ U.card * ((∏ u ∈ U, (u - 1) : ℕ) : ℚ)) : ℝ) := by
    exact_mod_cast hq
  simpa using hr

private lemma padicValNat_finset_prod' {p : ℕ} [Fact p.Prime] (U : Finset ℕ) (f : ℕ → ℕ)
    (hf : ∀ u ∈ U, f u ≠ 0) :
    padicValNat p (∏ u ∈ U, f u) = ∑ u ∈ U, padicValNat p (f u) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht : ∏ u ∈ t, f u ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun u hu => hf u (Finset.mem_insert_of_mem hu)
    rw [padicValNat.mul ha ht, ih fun u hu => hf u (Finset.mem_insert_of_mem hu)]

/-- No finite set of distinct primes `≥ 5` has Euler product equal to `100 / 91`
(since `v₅(100) = 2` while `v₅(∏_{u ∈ U} u) ≤ 1`). -/
private lemma no_euler_prod_eq_100_91 {U : Finset ℕ}
    (hU : ∀ u ∈ U, u.Prime ∧ 5 ≤ u) :
    ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) ≠ (100 : ℚ) / 91 := by
  intro heq
  rw [euler_prod_eq_div U (fun u hu => (hU u hu).1.two_le)] at heq
  have hden_pos : 0 < ∏ u ∈ U, (u - 1) :=
    Finset.prod_pos fun u hu => by have := (hU u hu).1.two_le; omega
  have hnum_pos : 0 < ∏ u ∈ U, u :=
    Finset.prod_pos fun u hu => (hU u hu).1.pos
  have hden_q : ((∏ u ∈ U, (u - 1) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hden_q (by norm_num)] at heq
  have hnat : 91 * ∏ u ∈ U, u = 100 * ∏ u ∈ U, (u - 1) := by
    have : ((91 * ∏ u ∈ U, u : ℕ) : ℚ) = ((100 * ∏ u ∈ U, (u - 1) : ℕ) : ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast this
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hv5_rhs : 2 ≤ padicValNat 5 (100 * ∏ u ∈ U, (u - 1)) := by
    rw [padicValNat.mul (by norm_num) hden_pos.ne']
    have h100 : padicValNat 5 100 = 2 := by
      have : 100 = 5 ^ 2 * 4 := by norm_num
      rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 4), add_zero]
    omega
  have hv5_lhs : padicValNat 5 (91 * ∏ u ∈ U, u) ≤ 1 := by
    rw [padicValNat.mul (by norm_num) hnum_pos.ne',
        padicValNat.eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 91), zero_add]
    rw [padicValNat_finset_prod' U (fun u => u) (fun u hu => (hU u hu).1.ne_zero)]
    have hle : ∑ u ∈ U, padicValNat 5 u ≤ ∑ u ∈ U, (if u = 5 then 1 else 0) := by
      apply Finset.sum_le_sum
      intro u hu
      by_cases hu5 : u = 5
      · subst hu5; simp
      · simp only [hu5, ↓reduceIte]
        have hndvd : ¬ 5 ∣ u := by
          intro hdvd
          exact hu5 ((Nat.prime_dvd_prime_iff_eq (by decide) (hU u hu).1).1 hdvd).symm
        rw [padicValNat.eq_zero_of_not_dvd hndvd]
    have hite : ∑ u ∈ U, (if u = 5 then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> omega
    omega
  rw [hnat] at hv5_lhs
  omega

/-- Generic minimal crossing index for an integer Euler-product prefix sequence. -/
private lemma exists_crossing_index {v : ℕ → ℕ} {m A B : ℕ}
    (hBA : B < A)
    (hfull : A * ∏ i ∈ Finset.range m, (v i - 1) < B * ∏ i ∈ Finset.range m, v i)
    (hnondeg : ∀ j ≤ m, A * ∏ i ∈ Finset.range j, (v i - 1) ≠ B * ∏ i ∈ Finset.range j, v i) :
    ∃ n, 1 ≤ n ∧ n ≤ m ∧
      (∀ j < n, B * ∏ i ∈ Finset.range j, v i < A * ∏ i ∈ Finset.range j, (v i - 1)) ∧
      A * ∏ i ∈ Finset.range n, (v i - 1) < B * ∏ i ∈ Finset.range n, v i := by
  classical
  let P : ℕ → Prop := fun k =>
    A * ∏ i ∈ Finset.range k, (v i - 1) < B * ∏ i ∈ Finset.range k, v i
  have hex : ∃ k, P k := ⟨m, hfull⟩
  set n := Nat.find hex
  have hn_spec : P n := Nat.find_spec hex
  have hn_le : n ≤ m := Nat.find_min' hex hfull
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_spec
    simp only [P, Finset.range_zero, Finset.prod_empty, mul_one] at hn_spec
    omega
  refine ⟨n, hn_pos, hn_le, ?_, hn_spec⟩
  intro j hjn
  have hnot : ¬ P j := Nat.find_min hex hjn
  have hne : A * ∏ i ∈ Finset.range j, (v i - 1) ≠ B * ∏ i ∈ Finset.range j, v i :=
    hnondeg j (by omega)
  dsimp only [P] at hnot
  omega

/-- Exact identity `p / (p - 1) - ratio p e = (p + 1) / ((p - 1) * (p ^ e + 1))`. -/
private lemma ratio_gap_eq {p e : ℕ} (hp : p.Prime) :
    (p : ℚ) / ((p : ℚ) - 1) - ratio p e =
      ((p : ℚ) + 1) / (((p : ℚ) - 1) * ((p : ℚ) ^ e + 1)) := by
  rw [ratio_val hp]
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hsub : (p : ℚ) - 1 ≠ 0 := by linarith
  have h1pe : (p : ℚ) ^ e + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- For any prime `q` and `f ≥ 3`, `1 + 1 / q < ratio q f`. -/
private lemma one_add_inv_lt_ratio {q f : ℕ} (hq : q.Prime) (hf : 3 ≤ f) :
    1 + 1 / (q : ℚ) < ratio q f := by
  rw [ratio_val hq]
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq.two_le
  have hq_pos : (0 : ℚ) < q := by linarith
  have hsub : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  rw [one_add_div hq_pos.ne', div_lt_div_iff₀ hq_pos (mul_pos hsub (by positivity))]
  have hqf_ge : (q : ℚ) ^ 3 ≤ (q : ℚ) ^ f := pow_le_pow_right₀ (by linarith) hf
  have hq3_gt : (q : ℚ) ^ 2 + q < (q : ℚ) ^ 3 := by nlinarith
  have hdiff : (q : ℚ) * ((q : ℚ) ^ (f + 1) - 1) -
      ((q : ℚ) + 1) * (((q : ℚ) - 1) * ((q : ℚ) ^ f + 1)) =
      (q : ℚ) ^ f - (q : ℚ) ^ 2 - (q : ℚ) + 1 := by
    rw [pow_succ]; ring
  linarith

/-- Helper: sorted list properties for a `Finset ℕ`. -/
private lemma sort_prefix_subset {U : Finset ℕ} {j : ℕ} (hj : j ≤ (U.sort (· ≤ ·)).length) :
    ((Finset.range j).image (fun i => (U.sort (· ≤ ·))[i]!)) ⊆ U := by
  intro x hx
  rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
  have hi' : i < (U.sort (· ≤ ·)).length := lt_of_lt_of_le (Finset.mem_range.1 hi) hj
  rw [getElem!_pos _ i hi']
  exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')

private lemma sort_prod_prefix_eq {U : Finset ℕ} {j : ℕ} (hj : j ≤ (U.sort (· ≤ ·)).length)
    (g : ℕ → ℚ) :
    ∏ x ∈ (Finset.range j).image (fun i => (U.sort (· ≤ ·))[i]!), g x =
      ∏ i ∈ Finset.range j, g ((U.sort (· ≤ ·))[i]!) := by
  set L := U.sort (· ≤ ·)
  have hnodup : L.Nodup := Finset.sort_nodup U (· ≤ ·)
  rw [Finset.prod_image]
  intro a ha b hb hab
  have ha' : a < L.length := lt_of_lt_of_le (Finset.mem_range.1 ha) hj
  have hb' : b < L.length := lt_of_lt_of_le (Finset.mem_range.1 hb) hj
  dsimp only at hab
  rw [getElem!_pos L a ha', getElem!_pos L b hb'] at hab
  exact (List.Nodup.getElem_inj_iff hnodup).1 hab

private lemma sort_prod_all_eq {U : Finset ℕ} (g : ℕ → ℚ) :
    ∏ u ∈ U, g u = ∏ i ∈ Finset.range U.card, g ((U.sort (· ≤ ·))[i]!) := by
  set L := U.sort (· ≤ ·)
  have hlen : L.length = U.card := Finset.length_sort _
  have hnodup : L.Nodup := Finset.sort_nodup U (· ≤ ·)
  symm
  refine Finset.prod_bij (fun i _ => L[i]!)
    (fun i hi => by
      have hi' : i < L.length := by have := Finset.mem_range.1 hi; omega
      rw [getElem!_pos L i hi']
      exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi'))
    ?_ ?_ (fun _ _ => rfl)
  · intro i hi j hj hij
    have hi' : i < L.length := by have := Finset.mem_range.1 hi; omega
    have hj' : j < L.length := by have := Finset.mem_range.1 hj; omega
    rw [getElem!_pos L i hi', getElem!_pos L j hj'] at hij
    exact (List.Nodup.getElem_inj_iff hnodup).1 hij
  · intro u hu
    have hmem : u ∈ L := (Finset.mem_sort (· ≤ ·)).2 hu
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
    exact ⟨i, Finset.mem_range.2 (by omega), by rw [getElem!_pos L i hi]⟩

set_option maxHeartbeats 400000 in
/-- **Stage-2 Multi-Step Near-Miss Bound (`stage2_NM_r`)**:
If `ratio q f * ∏_{s ∈ St} s/(s-1) = A / B` with `q ≥ 13`, all `s ∈ St` prime `≥ 13`, `q ∉ St`,
no Euler subset of `insert q St` equals `A / B`, and `2 ^ St.card ≤ f`, then
`q ^ (f - 2 ^ St.card) < 3 * (13 / 12) ^ St.card * (4 * A) ^ (2 ^ St.card)`. -/
private theorem stage2_NM_r {q f A B : ℕ} {St : Finset ℕ}
    (hq : q.Prime) (hq13 : 13 ≤ q) (hf : 2 ≤ f)
    (hA : 0 < A) (hB : 0 < B) (hBA : B < A)
    (hSt : ∀ s ∈ St, s.Prime ∧ 13 ≤ s) (hqSt : q ∉ St)
    (heq : ratio q f * ∏ s ∈ St, ((s : ℚ) / ((s : ℚ) - 1)) = (A : ℚ) / (B : ℚ))
    (hno_eq : ∀ U : Finset ℕ, U ⊆ insert q St →
      ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) ≠ (A : ℚ) / (B : ℚ))
    (hf_ge : 2 ^ St.card ≤ f) :
    ((q : ℝ) ^ (f - 2 ^ St.card)) <
      3 * ((13 : ℝ) / 12) ^ St.card * (4 * (A : ℝ)) ^ (2 ^ St.card) := by
  set r := St.card with hr_def
  have hApos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  -- Case r = 0: directly from lemma_G1
  rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
  · have hSt_empty : St = ∅ := Finset.card_eq_zero.1 hr0
    subst hSt_empty
    simp only [Finset.prod_empty, mul_one] at heq
    have hG1 := lemma_G1 hq hf hA hB heq
    have hG1_r : ((q : ℝ) ^ (f - 1)) < 2 * (A : ℝ) := by exact_mod_cast hG1
    simp only [hr0, pow_zero, mul_one, pow_one]
    linarith
  -- Case r ≥ 1: sort U := insert q St
  set U := insert q St with hU_def
  have hU_card : U.card = r + 1 := by rw [hU_def, Finset.card_insert_of_notMem hqSt, hr_def]
  have hU_prop : ∀ u ∈ U, u.Prime ∧ 13 ≤ u := by
    intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · exact ⟨hq, hq13⟩
    · exact hSt u hu'
  set L := U.sort (· ≤ ·) with hL_def
  have hL_len : L.length = r + 1 := by rw [hL_def, Finset.length_sort, hU_card]
  let w : ℕ → ℕ := fun i => L[i]!
  have hw_mem : ∀ i < r + 1, w i ∈ U := by
    intro i hi
    have hi' : i < L.length := by omega
    dsimp only [w]; rw [getElem!_pos L i hi']
    exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
  have hw_ge13 : ∀ i < r + 1, 13 ≤ w i := fun i hi => (hU_prop _ (hw_mem i hi)).2
  have hw_ge2 : ∀ i < r + 1, 2 ≤ w i := fun i hi => by have := hw_ge13 i hi; omega
  have hw_mono : ∀ i j, i ≤ j → j < r + 1 → w i ≤ w j := by
    intro i j hij hj
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    dsimp only [w]; rw [getElem!_pos L i hi', getElem!_pos L j hj']
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 (Finset.pairwise_sort U (· ≤ ·)) i j hi' hj' hlt
  have hprod_pref : ∀ j ≤ r + 1,
      ∏ i ∈ Finset.range j, ((w i : ℚ) / ((w i : ℚ) - 1)) =
        ((∏ i ∈ Finset.range j, w i : ℕ) : ℚ) /
          ((∏ i ∈ Finset.range j, (w i - 1) : ℕ) : ℚ) := by
    intro j hj
    rw [Finset.prod_div_distrib]
    congr 1
    · simp
    · rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have h2 := hw_ge2 i (by have := Finset.mem_range.1 hi; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ w i), Nat.cast_one]
  -- Full product exceeds A / B
  have hfull_gt : (A : ℚ) / (B : ℚ) < ∏ i ∈ Finset.range (r + 1), ((w i : ℚ) / ((w i : ℚ) - 1)) := by
    have h1 : ∏ i ∈ Finset.range (r + 1), ((w i : ℚ) / ((w i : ℚ) - 1)) =
        ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) := by
      rw [← hU_card]; exact (sort_prod_all_eq (U := U) (fun u => (u : ℚ) / ((u : ℚ) - 1))).symm
    rw [h1, hU_def, Finset.prod_insert hqSt, ← heq]
    have hlt : ratio q f < (q : ℚ) / ((q : ℚ) - 1) := ratio_lt_limit hq f
    have hSt_pos : 0 < ∏ s ∈ St, ((s : ℚ) / ((s : ℚ) - 1)) :=
      euler_prod_pos St fun s hs => by have := (hSt s hs).2; omega
    exact mul_lt_mul_of_pos_right hlt hSt_pos
  have hfull_nat : A * ∏ i ∈ Finset.range (r + 1), (w i - 1) < B * ∏ i ∈ Finset.range (r + 1), w i := by
    rw [hprod_pref (r + 1) le_rfl] at hfull_gt
    have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    have hYq : (0 : ℚ) < ((∏ i ∈ Finset.range (r + 1), (w i - 1) : ℕ) : ℚ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by have := hw_ge2 i (Finset.mem_range.1 hi); omega
    rw [div_lt_div_iff₀ hBq hYq] at hfull_gt
    have hcast : ((A * ∏ i ∈ Finset.range (r + 1), (w i - 1) : ℕ) : ℚ) <
        ((B * ∏ i ∈ Finset.range (r + 1), w i : ℕ) : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; linarith
    exact_mod_cast hcast
  have hnondeg : ∀ j ≤ r + 1,
      A * ∏ i ∈ Finset.range j, (w i - 1) ≠ B * ∏ i ∈ Finset.range j, w i := by
    intro j hj heqj
    have hjl : j ≤ (U.sort (· ≤ ·)).length := by rw [← hL_def]; omega
    have hsub : (Finset.range j).image w ⊆ U := sort_prefix_subset hjl
    apply hno_eq ((Finset.range j).image w) hsub
    rw [sort_prod_prefix_eq hjl (fun u => (u : ℚ) / ((u : ℚ) - 1)), hprod_pref j hj]
    have hBq : (B : ℚ) ≠ 0 := by positivity
    have hYq : ((∏ i ∈ Finset.range j, (w i - 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < ∏ i ∈ Finset.range j, (w i - 1) :=
        Finset.prod_pos fun i hi => by have := hw_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
      positivity
    rw [div_eq_div_iff hYq hBq]
    have hcast : ((B * ∏ i ∈ Finset.range j, w i : ℕ) : ℚ) =
        ((A * ∏ i ∈ Finset.range j, (w i - 1) : ℕ) : ℚ) := by exact_mod_cast heqj.symm
    rw [Nat.cast_mul, Nat.cast_mul] at hcast; linarith
  obtain ⟨m2, hm2_1, hm2_le, hpref, hcross⟩ := exists_crossing_index hBA hfull_nat hnondeg
  -- Split on m2 ≤ r vs m2 = r + 1
  rcases Nat.lt_or_eq_of_le hm2_le with hm2_lt | hm2_eq
  · -- Subcase 2A: m2 ≤ r. First show q must lie in the prefix Pref := (range m2).image w
    set Pref := (Finset.range m2).image w
    have hm2l : m2 ≤ (U.sort (· ≤ ·)).length := by rw [← hL_def]; omega
    have hPref_sub : Pref ⊆ U := sort_prefix_subset hm2l
    have hP_m2_gt : (A : ℚ) / (B : ℚ) < ∏ u ∈ Pref, ((u : ℚ) / ((u : ℚ) - 1)) := by
      rw [sort_prod_prefix_eq hm2l (fun u => (u : ℚ) / ((u : ℚ) - 1)), hprod_pref m2 (by omega)]
      have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
      have hYq : (0 : ℚ) < ((∏ i ∈ Finset.range m2, (w i - 1) : ℕ) : ℚ) := by
        exact_mod_cast Finset.prod_pos fun i hi => by
          have := hw_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
      rw [div_lt_div_iff₀ hBq hYq]
      have hcast : ((A * ∏ i ∈ Finset.range m2, (w i - 1) : ℕ) : ℚ) <
          ((B * ∏ i ∈ Finset.range m2, w i : ℕ) : ℚ) := by exact_mod_cast hcross
      rw [Nat.cast_mul, Nat.cast_mul] at hcast; linarith
    have hq_in_Pref : q ∈ Pref := by
      by_contra hq_not
      have hPref_St : Pref ⊆ St := by
        intro x hx
        rcases Finset.mem_insert.1 (hPref_sub hx) with rfl | hx'
        · exact absurd hx hq_not
        · exact hx'
      have hle_St := euler_prod_mono_subset hPref_St (fun s hs => by have := (hSt s hs).2; omega)
      have hrat1 : 1 < ratio q f := one_lt_ratio hq hf
      have hSt_pos := euler_prod_pos St (fun s hs => by have := (hSt s hs).2; omega)
      have hlt_AB : ∏ s ∈ St, ((s : ℚ) / ((s : ℚ) - 1)) < (A : ℚ) / (B : ℚ) := by
        rw [← heq]; nlinarith
      linarith
    -- Now bound q^f using the gap P_{m2} - A/B
    set Spref := Pref.erase q
    have hSpref_sub : Spref ⊆ St := by
      intro x hx
      have hx_ne := (Finset.mem_erase.1 hx).1
      rcases Finset.mem_insert.1 (hPref_sub (Finset.mem_erase.1 hx).2) with rfl | hx'
      · exact absurd rfl hx_ne
      · exact hx'
    have hSpref_card : Spref.card ≤ r := by
      exact le_trans (Finset.card_le_card hSpref_sub) (le_of_eq hr_def)
    have hSpref_le_13 : ∏ s ∈ Spref, ((s : ℚ) / ((s : ℚ) - 1)) ≤ ((13 : ℚ) / 12) ^ r := by
      have h1 := euler_prod_le_13_12 Spref (fun s hs => (hSt s (hSpref_sub hs)).2)
      have h2 : ((13 : ℚ) / 12) ^ Spref.card ≤ ((13 : ℚ) / 12) ^ r :=
        pow_le_pow_right₀ (by norm_num) hSpref_card
      exact h1.trans h2
    -- P_{m2} - A/B ≤ (q/(q-1) - ratio q f) * P_{Spref}
    have hgap_upper : ∏ u ∈ Pref, ((u : ℚ) / ((u : ℚ) - 1)) - (A : ℚ) / (B : ℚ) ≤
        ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ((13 : ℚ) / 12) ^ r := by
      have hPref_split : ∏ u ∈ Pref, ((u : ℚ) / ((u : ℚ) - 1)) =
          ((q : ℚ) / ((q : ℚ) - 1)) * ∏ s ∈ Spref, ((s : ℚ) / ((s : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase Pref _ hq_in_Pref]
      have hAB_ge : ratio q f * ∏ s ∈ Spref, ((s : ℚ) / ((s : ℚ) - 1)) ≤ (A : ℚ) / (B : ℚ) := by
        rw [← heq]
        have hrat_pos : 0 < ratio q f := by linarith [one_lt_ratio hq hf]
        exact mul_le_mul_of_nonneg_left
          (euler_prod_mono_subset hSpref_sub fun s hs => by have := (hSt s hs).2; omega) hrat_pos.le
      have hdiff_pos : 0 ≤ (q : ℚ) / ((q : ℚ) - 1) - ratio q f :=
        sub_nonneg.2 (ratio_lt_limit hq f).le
      calc ∏ u ∈ Pref, ((u : ℚ) / ((u : ℚ) - 1)) - (A : ℚ) / (B : ℚ)
          ≤ ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ∏ s ∈ Spref, ((s : ℚ) / ((s : ℚ) - 1)) := by
            rw [hPref_split]; linarith
        _ ≤ ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ((13 : ℚ) / 12) ^ r :=
            mul_le_mul_of_nonneg_left hSpref_le_13 hdiff_pos
    -- Lower bound P_{m2} - A/B ≥ 1 / (B * Y_{m2}) > 1 / (A * Y_{m2})
    set Ym2 : ℕ := ∏ i ∈ Finset.range m2, (w i - 1)
    set Xm2 : ℕ := ∏ i ∈ Finset.range m2, w i
    have hYm2_pos : 0 < Ym2 :=
      Finset.prod_pos fun i hi => by have := hw_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
    have hgap_lower : (1 : ℚ) / ((A : ℚ) * (Ym2 : ℚ)) <
        ∏ u ∈ Pref, ((u : ℚ) / ((u : ℚ) - 1)) - (A : ℚ) / (B : ℚ) := by
      rw [sort_prod_prefix_eq hm2l (fun u => (u : ℚ) / ((u : ℚ) - 1)), hprod_pref m2 (by omega)]
      have hBq : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
      have hAq : (0 : ℚ) < (A : ℚ) := by exact_mod_cast hA
      have hYq : (0 : ℚ) < (Ym2 : ℚ) := by exact_mod_cast hYm2_pos
      have hsub_id : (Xm2 : ℚ) / (Ym2 : ℚ) - (A : ℚ) / (B : ℚ) =
          ((B : ℚ) * (Xm2 : ℚ) - (A : ℚ) * (Ym2 : ℚ)) / ((B : ℚ) * (Ym2 : ℚ)) := by
        field_simp
      rw [hsub_id]
      have hnum1 : (1 : ℚ) ≤ (B : ℚ) * (Xm2 : ℚ) - (A : ℚ) * (Ym2 : ℚ) := by
        have h1 : A * Ym2 + 1 ≤ B * Xm2 := hcross
        have hcast : (A : ℚ) * (Ym2 : ℚ) + 1 ≤ (B : ℚ) * (Xm2 : ℚ) := by exact_mod_cast h1
        linarith
      have hlt_den : (B : ℚ) * (Ym2 : ℚ) < (A : ℚ) * (Ym2 : ℚ) :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hBA) hYq
      calc (1 : ℚ) / ((A : ℚ) * (Ym2 : ℚ))
          < 1 / ((B : ℚ) * (Ym2 : ℚ)) := one_div_lt_one_div_of_lt (mul_pos hBq hYq) hlt_den
        _ ≤ ((B : ℚ) * (Xm2 : ℚ) - (A : ℚ) * (Ym2 : ℚ)) / ((B : ℚ) * (Ym2 : ℚ)) :=
            div_le_div_of_nonneg_right hnum1 (mul_pos hBq hYq).le
    -- Upper bound q/(q-1) - ratio q f < 2 / q^f
    have hrat_gap : (q : ℚ) / ((q : ℚ) - 1) - ratio q f < 2 / (q : ℚ) ^ f := by
      rw [ratio_gap_eq hq]
      have hq13_q : (13 : ℚ) ≤ q := by exact_mod_cast hq13
      have hqf_pos : (0 : ℚ) < (q : ℚ) ^ f := by positivity
      rw [div_lt_div_iff₀ (mul_pos (by linarith) (by positivity)) hqf_pos]
      nlinarith
    have hqf_lt_q : (q : ℚ) ^ f < 2 * ((13 : ℚ) / 12) ^ r * ((A : ℚ) * (Ym2 : ℚ)) := by
      have hcomb : (1 : ℚ) / ((A : ℚ) * (Ym2 : ℚ)) < (2 / (q : ℚ) ^ f) * ((13 : ℚ) / 12) ^ r := by
        have h1 := lt_of_lt_of_le hgap_lower hgap_upper
        have h2 : ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ((13 : ℚ) / 12) ^ r <
            (2 / (q : ℚ) ^ f) * ((13 : ℚ) / 12) ^ r :=
          mul_lt_mul_of_pos_right hrat_gap (by positivity)
        linarith
      have hAY_pos : (0 : ℚ) < (A : ℚ) * (Ym2 : ℚ) := by
        have : 0 < A * Ym2 := Nat.mul_pos hA hYm2_pos
        exact_mod_cast this
      have hqf_pos : (0 : ℚ) < (q : ℚ) ^ f := by positivity
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ hAY_pos hqf_pos] at hcomb
      linarith
    have hqf_lt_r : (q : ℝ) ^ f < 2 * ((13 : ℝ) / 12) ^ r * ((A : ℝ) * (Ym2 : ℝ)) := by
      have h : (((q : ℚ) ^ f : ℚ) : ℝ) <
          ((2 * ((13 : ℚ) / 12) ^ r * ((A : ℚ) * (Ym2 : ℚ)) : ℚ) : ℝ) := by exact_mod_cast hqf_lt_q
      simpa using h
    -- Apply euler_prefix_bound at m = m2 ≤ r
    have hU_m2 := euler_prefix_bound (v := w) (m := m2) (A := A) (B := B)
      hm2_1 hB hBA (fun i hi => hw_ge2 i (by omega))
      (fun i j hij hj => hw_mono i j hij (by omega)) hpref hcross
    have hlog_ge : 1 / (A : ℝ) ≤ Real.log ((A : ℝ) / (B : ℝ)) := by
      have hgap_r : (1 : ℝ) ≤ (A : ℝ) - (B : ℝ) := by
        have : B + 1 ≤ A := hBA
        have : (B : ℝ) + 1 ≤ (A : ℝ) := by exact_mod_cast this
        linarith
      calc 1 / (A : ℝ) ≤ ((A : ℝ) - (B : ℝ)) / (A : ℝ) :=
            div_le_div_of_nonneg_right hgap_r hApos.le
        _ ≤ Real.log ((A : ℝ) / (B : ℝ)) := log_div_ge_sub_div hApos hBpos
    have hbase_le : 8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ)) ≤ (4 * (A : ℝ)) ^ 2 := by
      have hlog_pos : 0 < Real.log ((A : ℝ) / (B : ℝ)) := lt_of_lt_of_le (by positivity) hlog_ge
      rw [div_le_iff₀ hlog_pos]
      calc 8 * (A : ℝ) ≤ 16 * (A : ℝ) := by linarith
        _ = (4 * (A : ℝ)) ^ 2 * (1 / (A : ℝ)) := by field_simp; ring
        _ ≤ (4 * (A : ℝ)) ^ 2 * Real.log ((A : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_ge (by positivity)
    have hAY_lt : (A : ℝ) * (Ym2 : ℝ) < (4 * (A : ℝ)) ^ (2 ^ r) := by
      have h1 : (A : ℝ) * (Ym2 : ℝ) <
          (8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ))) ^ (2 ^ (m2 - 1)) := by
        have hmul := mul_lt_mul_of_pos_left hU_m2 hApos
        have hsimp : (A : ℝ) * ((1 / (A : ℝ)) *
            (8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ))) ^ (2 ^ (m2 - 1))) =
            (8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ))) ^ (2 ^ (m2 - 1)) := by field_simp
        linarith
      have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
      have hlog_pos : 0 < Real.log ((A : ℝ) / (B : ℝ)) := lt_of_lt_of_le (by positivity) hlog_ge
      have h2 : (8 * (A : ℝ) / Real.log ((A : ℝ) / (B : ℝ))) ^ (2 ^ (m2 - 1)) ≤
          ((4 * (A : ℝ)) ^ 2) ^ (2 ^ (m2 - 1)) :=
        pow_le_pow_left₀ (by positivity) hbase_le _
      have h3 : ((4 * (A : ℝ)) ^ 2) ^ (2 ^ (m2 - 1)) ≤ ((4 * (A : ℝ)) ^ 2) ^ (2 ^ (r - 1)) := by
        apply pow_le_pow_right₀ (by nlinarith)
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have h4 : ((4 * (A : ℝ)) ^ 2) ^ (2 ^ (r - 1)) = (4 * (A : ℝ)) ^ (2 ^ r) := by
        rw [← pow_mul, mul_comm 2, ← pow_succ, Nat.sub_add_cancel hr_pos]
      linarith
    have hqf_mono : (q : ℝ) ^ (f - 2 ^ r) ≤ (q : ℝ) ^ f :=
      pow_le_pow_right₀ (by exact_mod_cast hq.one_lt.le) (Nat.sub_le f _)
    have hcomb2 : 2 * ((13 : ℝ) / 12) ^ r * ((A : ℝ) * (Ym2 : ℝ)) <
        3 * ((13 : ℝ) / 12) ^ r * (4 * (A : ℝ)) ^ (2 ^ r) := by
      have h1 : 2 * ((13 : ℝ) / 12) ^ r * ((A : ℝ) * (Ym2 : ℝ)) <
          2 * ((13 : ℝ) / 12) ^ r * (4 * (A : ℝ)) ^ (2 ^ r) :=
        mul_lt_mul_of_pos_left hAY_lt (by positivity)
      have hpos_term : (0 : ℝ) < ((13 : ℝ) / 12) ^ r * (4 * (A : ℝ)) ^ (2 ^ r) := by positivity
      linarith
    linarith
  · -- Subcase 2B: m2 = r + 1
    -- Split on r = 1 vs r ≥ 2
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr_pos) with hr1 | hr2
    · -- r = 1: St = {s}, directly from lemma_NM
      obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.1 hr1.symm
      subst hs_eq
      have hs_mem : s ∈ ({s} : Finset ℕ) := Finset.mem_singleton_self s
      have hs_p : s.Prime := (hSt s hs_mem).1
      have hqs : q ≠ s := fun h => hqSt (h ▸ hs_mem)
      simp only [Finset.prod_singleton] at heq
      have hNM := lemma_NM hq hs_p hqs hf hA hB heq
      have hNM_r : (q : ℝ) ^ (f - 2) < 3 * (A : ℝ) * (B : ℝ) := by exact_mod_cast hNM
      have hB_lt_A : (B : ℝ) < (A : ℝ) := by exact_mod_cast hBA
      have hcard1 : r = 1 := by rw [hr_def, Finset.card_singleton]
      rw [hcard1]; norm_num
      have h1 : 3 * (A : ℝ) * (B : ℝ) < 3 * (A : ℝ) * (A : ℝ) := by nlinarith
      have h2 : 3 * (A : ℝ) * (A : ℝ) < 3 * ((13 : ℝ) / 12) * (4 * (A : ℝ)) ^ 2 := by nlinarith
      linarith
    · -- r ≥ 2, so m2 = r + 1 ≥ 3. Locate index k of q in L (length r + 1).
      have hq_mem_L : q ∈ L := (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_insert_self q St)
      obtain ⟨k, hk_lt, hLk⟩ := List.mem_iff_getElem.1 hq_mem_L
      have hwk : w k = q := by dsimp only [w]; rw [getElem!_pos L k hk_lt, hLk]
      have hk_le_r : k ≤ r := by omega
      -- Choose skip index k' < r and paired Euler prime s_last ∈ St:
      -- If k = r (q is last element w r), take k' = r - 1 and s_last = w (r - 1).
      -- If k < r (q = w k), take k' = k and s_last = w r.
      -- In BOTH cases, set RemIdx := (Finset.range r).erase k', so:
      --   St = insert s_last (RemIdx.image w), s_last ∉ RemIdx.image w,
      --   q ≠ s_last, and we apply euler_prefix_skip_bound at m = r + 1, k'.
      set k' := if k = r then r - 1 else k
      set s_idx := if k = r then r - 1 else r
      have hk'_lt : k' < r := by dsimp only [k']; split_ifs <;> omega
      have hs_idx_lt : s_idx < r + 1 := by dsimp only [s_idx]; split_ifs <;> omega
      have hs_idx_ne_k : s_idx ≠ k := by dsimp only [s_idx]; split_ifs <;> omega
      set s_last := w s_idx
      have hnodup : L.Nodup := Finset.sort_nodup U (· ≤ ·)
      have hq_ne_s : q ≠ s_last := by
        intro h
        have h1 : L[k] = L[s_idx] := by
          dsimp only [s_last, w] at h
          rw [getElem!_pos L s_idx (by omega)] at h
          exact hLk.trans h
        exact hs_idx_ne_k ((List.Nodup.getElem_inj_iff hnodup).1 h1).symm
      have hs_mem_St : s_last ∈ St := by
        have hm := hw_mem s_idx hs_idx_lt
        rcases Finset.mem_insert.1 hm with h | h
        · exact absurd h.symm hq_ne_s
        · exact h
      have hs_p : s_last.Prime := (hSt s_last hs_mem_St).1
      -- Define Rem := (range r).erase k' and RemSet := Rem.image w
      set Rem := (Finset.range r).erase k'
      set RemSet := Rem.image w
      have hRem_card : Rem.card = r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.2 hk'_lt), Finset.card_range]
      have hw_inj : ∀ a ∈ Finset.range (r + 1), ∀ b ∈ Finset.range (r + 1), w a = w b → a = b := by
        intro a ha b hb hab
        have ha' : a < L.length := by have := Finset.mem_range.1 ha; omega
        have hb' : b < L.length := by have := Finset.mem_range.1 hb; omega
        dsimp only [w] at hab; rw [getElem!_pos L a ha', getElem!_pos L b hb'] at hab
        exact (List.Nodup.getElem_inj_iff hnodup).1 hab
      have hRemSet_card : RemSet.card = r - 1 := by
        rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
          hw_inj a (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase ha); omega))
            b (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hb); omega)) hab),
          hRem_card]
      have hRemSet_sub : RemSet ⊆ St.erase s_last := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨i, hi, rfl⟩
        have hi_ne_k' : i ≠ k' := (Finset.mem_erase.1 hi).1
        have hi_lt_r : i < r := Finset.mem_range.1 (Finset.mem_erase.1 hi).2
        have hi_ne_k : i ≠ k := by dsimp only [k'] at hi_ne_k'; split_ifs at hi_ne_k' <;> omega
        have hi_ne_s : i ≠ s_idx := by dsimp only [k', s_idx] at *; split_ifs at * <;> omega
        have hwi_ne_q : w i ≠ q := fun h => hi_ne_k (hw_inj i (Finset.mem_range.2 (by omega))
          k (Finset.mem_range.2 (by omega)) (h.trans hwk.symm))
        have hwi_ne_s : w i ≠ s_last := fun h => hi_ne_s (hw_inj i (Finset.mem_range.2 (by omega))
          s_idx (Finset.mem_range.2 (by omega)) h)
        have hwi_St : w i ∈ St := by
          rcases Finset.mem_insert.1 (hw_mem i (by omega)) with h | h
          · exact absurd h hwi_ne_q
          · exact h
        exact Finset.mem_erase.2 ⟨hwi_ne_s, hwi_St⟩
      have hRemSet_eq : RemSet = St.erase s_last :=
        Finset.eq_of_subset_of_card_le hRemSet_sub (by
          rw [hRemSet_card, Finset.card_erase_of_mem hs_mem_St, hr_def])
      -- Express ∏_{s ∈ St} = (s_last / (s_last - 1)) * (X_rem / Y_rem)
      set X_rem : ℕ := ∏ i ∈ Rem, w i
      set Y_rem : ℕ := ∏ i ∈ Rem, (w i - 1)
      have hXrem_pos : 0 < X_rem := Finset.prod_pos fun i hi => by
        have := hw_ge2 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega); omega
      have hYrem_pos : 0 < Y_rem := Finset.prod_pos fun i hi => by
        have := hw_ge2 i (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega); omega
      have hXrem_eq : X_rem = ∏ s ∈ RemSet, s := by
        symm
        rw [Finset.prod_image (fun a ha b hb hab =>
          hw_inj a (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase ha); omega))
            b (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hb); omega)) hab)]
      have hYrem_eq : Y_rem = ∏ s ∈ RemSet, (s - 1) := by
        symm
        rw [Finset.prod_image (fun a ha b hb hab =>
          hw_inj a (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase ha); omega))
            b (Finset.mem_range.2 (by have := Finset.mem_range.1 (Finset.mem_of_mem_erase hb); omega)) hab)]
      have hRem_prod_q : ∏ s ∈ RemSet, ((s : ℚ) / ((s : ℚ) - 1)) = (X_rem : ℚ) / (Y_rem : ℚ) := by
        rw [euler_prod_eq_div RemSet (fun s hs => by
              have := (hSt s (Finset.mem_of_mem_erase (hRemSet_eq ▸ hs))).2; omega),
            ← hXrem_eq, ← hYrem_eq]
      -- Rewrite heq into lemma_NM form: ratio q f * (s_last / (s_last - 1)) = (A * Y_rem) / (B * X_rem)
      have hNM_eq : ratio q f * ((s_last : ℚ) / ((s_last : ℚ) - 1)) =
          ((A * Y_rem : ℕ) : ℚ) / ((B * X_rem : ℕ) : ℚ) := by
        rw [← Finset.mul_prod_erase St _ hs_mem_St, ← hRemSet_eq, hRem_prod_q] at heq
        have hXq : (X_rem : ℚ) ≠ 0 := by positivity
        have hYq : (Y_rem : ℚ) ≠ 0 := by positivity
        have hBq : (B : ℚ) ≠ 0 := by positivity
        push_cast
        have hmul : ratio q f * ((s_last : ℚ) / ((s_last : ℚ) - 1)) * ((X_rem : ℚ) / (Y_rem : ℚ)) =
            (A : ℚ) / (B : ℚ) := by linarith
        calc ratio q f * ((s_last : ℚ) / ((s_last : ℚ) - 1))
            = (ratio q f * ((s_last : ℚ) / ((s_last : ℚ) - 1)) * ((X_rem : ℚ) / (Y_rem : ℚ))) *
                ((Y_rem : ℚ) / (X_rem : ℚ)) := by field_simp
          _ = ((A : ℚ) / (B : ℚ)) * ((Y_rem : ℚ) / (X_rem : ℚ)) := by rw [hmul]
          _ = (A : ℚ) * (Y_rem : ℚ) / ((B : ℚ) * (X_rem : ℚ)) := by ring
      have hNM := lemma_NM hq hs_p hq_ne_s hf (Nat.mul_pos hA hYrem_pos) (Nat.mul_pos hB hXrem_pos) hNM_eq
      have hNM_r : (q : ℝ) ^ (f - 2) < 3 * ((A : ℝ) * (Y_rem : ℝ)) * ((B : ℝ) * (X_rem : ℝ)) := by
        have h : ((q ^ (f - 2) : ℕ) : ℝ) < ((3 * (A * Y_rem) * (B * X_rem) : ℕ) : ℝ) := by
          exact_mod_cast hNM
        simpa [Nat.cast_mul, Nat.cast_pow, mul_assoc] using h
      -- Bound X_rem ≤ (13/12)^(r-1) * Y_rem
      have hX_le_Y : (X_rem : ℝ) ≤ ((13 : ℝ) / 12) ^ (r - 1) * (Y_rem : ℝ) := by
        rw [hXrem_eq, hYrem_eq, ← hRemSet_card]
        exact euler_prod_real_le_13_12 RemSet (fun s hs =>
          (hSt s (Finset.mem_of_mem_erase (hRemSet_eq ▸ hs))).2)
      -- Apply euler_prefix_skip_bound at m = r + 1, k = k'
      have hskip := euler_prefix_skip_bound (v := w) (m := r + 1) (k := k')
        (A := A) (B := B) (by omega) (by omega) hB hBA
        hw_ge2 hw_mono (hm2_eq ▸ hpref) (hm2_eq ▸ hcross)
      have hskip' : (A : ℝ) * (Y_rem : ℝ) <
          (w k' : ℝ) ^ (2 ^ (r - 1 - k') - 1) * (4 * (A : ℝ)) ^ (2 ^ (r - 1)) := by
        have hYeq : ((∏ i ∈ (Finset.range (r + 1 - 1)).erase k', (w i - 1) : ℕ) : ℝ) = (Y_rem : ℝ) := by
          simp [Y_rem, Rem]
        rw [hYeq] at hskip
        have hmul := mul_lt_mul_of_pos_left hskip hApos
        have hpow16 : (16 * (A : ℝ) ^ 2) ^ (2 ^ (r + 1 - 3)) = (4 * (A : ℝ)) ^ (2 ^ (r - 1)) := by
          have h16 : 16 * (A : ℝ) ^ 2 = (4 * (A : ℝ)) ^ 2 := by ring
          rw [h16, ← pow_mul, mul_comm 2, ← pow_succ, show r + 1 - 3 + 1 = r - 1 by omega]
        have hexp_k' : r + 1 - 2 - k' = r - 1 - k' := by omega
        rw [hpow16, hexp_k'] at hmul
        have hsimp : (A : ℝ) * ((1 / (A : ℝ)) * (w k' : ℝ) ^ (2 ^ (r - 1 - k') - 1) *
            (4 * (A : ℝ)) ^ (2 ^ (r - 1))) =
            (w k' : ℝ) ^ (2 ^ (r - 1 - k') - 1) * (4 * (A : ℝ)) ^ (2 ^ (r - 1)) := by field_simp
        linarith
      -- Bound (w k') ^ (2^(r-1-k') - 1) ≤ q ^ (2^(r-1) - 1) (in fact = 1 when k = r, and w k' = q when k < r)
      have hwk'_pow : (w k' : ℝ) ^ (2 ^ (r - 1 - k') - 1) ≤ (q : ℝ) ^ (2 ^ (r - 1) - 1) := by
        by_cases hkr : k = r
        · have hk'_eq : k' = r - 1 := by simp [k', hkr]
          rw [hk'_eq, Nat.sub_self, pow_zero, Nat.sub_self, pow_zero]
          exact one_le_pow₀ (by exact_mod_cast hq.one_lt.le)
        · have hk'_eq : k' = k := by simp [k', hkr]
          rw [hk'_eq, hwk]
          apply pow_le_pow_right₀ (by exact_mod_cast hq.one_lt.le)
          exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
      have hAY_lt : (A : ℝ) * (Y_rem : ℝ) < (q : ℝ) ^ (2 ^ (r - 1) - 1) * (4 * (A : ℝ)) ^ (2 ^ (r - 1)) :=
        lt_of_lt_of_le hskip' (mul_le_mul_of_nonneg_right hwk'_pow (by positivity))
      -- Square hAY_lt and combine with hNM_r and hX_le_Y
      have hAY_sq : ((A : ℝ) * (Y_rem : ℝ)) ^ 2 <
          (q : ℝ) ^ (2 ^ r - 2) * (4 * (A : ℝ)) ^ (2 ^ r) := by
        have hsq := pow_lt_pow_left₀ hAY_lt (by positivity) (by norm_num : 2 ≠ 0)
        have hrhs : ((q : ℝ) ^ (2 ^ (r - 1) - 1) * (4 * (A : ℝ)) ^ (2 ^ (r - 1))) ^ 2 =
            (q : ℝ) ^ (2 ^ r - 2) * (4 * (A : ℝ)) ^ (2 ^ r) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          have he1 : (2 ^ (r - 1) - 1) * 2 = 2 ^ r - 2 := by
            have h1 : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow _ _ (by norm_num)
            have h2 : 2 ^ (r - 1) * 2 = 2 ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr_pos]
            omega
          have he2 : 2 ^ (r - 1) * 2 = 2 ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr_pos]
          rw [he1, he2]
        rwa [hrhs] at hsq
      have hB_le_A : (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hBA.le
      have h13_le : ((13 : ℝ) / 12) ^ (r - 1) ≤ ((13 : ℝ) / 12) ^ r :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
      have hcomb_qf : (q : ℝ) ^ (f - 2) <
          3 * ((13 : ℝ) / 12) ^ r * ((q : ℝ) ^ (2 ^ r - 2) * (4 * (A : ℝ)) ^ (2 ^ r)) := by
        calc (q : ℝ) ^ (f - 2)
            < 3 * ((A : ℝ) * (Y_rem : ℝ)) * ((B : ℝ) * (X_rem : ℝ)) := hNM_r
          _ ≤ 3 * ((A : ℝ) * (Y_rem : ℝ)) * ((A : ℝ) * (((13 : ℝ) / 12) ^ (r - 1) * (Y_rem : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul hB_le_A hX_le_Y (by positivity) hApos.le
          _ = 3 * ((13 : ℝ) / 12) ^ (r - 1) * ((A : ℝ) * (Y_rem : ℝ)) ^ 2 := by ring
          _ < 3 * ((13 : ℝ) / 12) ^ (r - 1) * ((q : ℝ) ^ (2 ^ r - 2) * (4 * (A : ℝ)) ^ (2 ^ r)) :=
              mul_lt_mul_of_pos_left hAY_sq (by positivity)
          _ ≤ 3 * ((13 : ℝ) / 12) ^ r * ((q : ℝ) ^ (2 ^ r - 2) * (4 * (A : ℝ)) ^ (2 ^ r)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h13_le (by norm_num)
      -- Cancel q ^ (2^r - 2) from both sides
      have h2r_ge2 : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr_pos
      have hsplit_q : (q : ℝ) ^ (f - 2) = (q : ℝ) ^ (f - 2 ^ r) * (q : ℝ) ^ (2 ^ r - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit_q] at hcomb_qf
      have hcomb_qf' : (q : ℝ) ^ (f - 2 ^ r) * (q : ℝ) ^ (2 ^ r - 2) <
          (3 * ((13 : ℝ) / 12) ^ r * (4 * (A : ℝ)) ^ (2 ^ r)) * (q : ℝ) ^ (2 ^ r - 2) := by
        linarith only [hcomb_qf]
      exact lt_of_mul_lt_mul_right hcomb_qf' (by positivity)

/-- **Stage-2 Residual Setup & Non-Degeneracy**:
Dividing `ratio p e * ratio q f * ∏_{s ∈ S} s/(s-1) = 100/91` by `ratio p e * ∏_{s ∈ S1} s/(s-1)`
for any `S1 ⊆ S` yields an exact Stage-2 equation whose RHS cannot equal any Euler subproduct
of `insert q (S \ S1)` (by `ratio_ne_100_91` and `no_inf_F1_target_100_91`). -/
private lemma stage2_residual_setup {p q e f : ℕ} {S S1 : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S) (hS1 : S1 ⊆ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91) :
    let A2 : ℕ := 100 * (1 + p ^ e) * ∏ s ∈ S1, (s - 1)
    let B2 : ℕ := 91 * σ 1 (p ^ e) * ∏ s ∈ S1, s
    0 < A2 ∧ 0 < B2 ∧ B2 < A2 ∧
      ratio q f * ∏ s ∈ S \ S1, ((s : ℚ) / ((s : ℚ) - 1)) = (A2 : ℚ) / (B2 : ℚ) ∧
      ∀ U : Finset ℕ, U ⊆ insert q (S \ S1) →
        ∏ u ∈ U, ((u : ℚ) / ((u : ℚ) - 1)) ≠ (A2 : ℚ) / (B2 : ℚ) := by
  intro A2 B2
  have hS1_ge2 : ∀ s ∈ S1, 2 ≤ s := fun s hs => by have := (hS s (hS1 hs)).2; omega
  have hS_ge2 : ∀ s ∈ S, 2 ≤ s := fun s hs => by have := (hS s hs).2; omega
  have hσ_pos : 0 < σ 1 (p ^ e) := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (p ^ e).divisors := Nat.one_mem_divisors.2 (pow_ne_zero e hp.ne_zero)
    have hle : 1 ^ 1 ≤ ∑ d ∈ (p ^ e).divisors, d ^ 1 :=
      Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    omega
  have hA2_pos : 0 < A2 := by
    dsimp only [A2]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity))
      (Finset.prod_pos fun s hs => by have := hS1_ge2 s hs; omega)
  have hB2_pos : 0 < B2 := by
    dsimp only [B2]
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hσ_pos)
      (Finset.prod_pos fun s hs => (hS s (hS1 hs)).1.pos)
  have hprod_S_split : ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) =
      (∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1))) * ∏ s ∈ S \ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
    rw [mul_comm, Finset.prod_sdiff hS1]
  have hS1_div := euler_prod_eq_div S1 hS1_ge2
  have hP1_pos : (0 : ℚ) < ratio p e * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) :=
    mul_pos (by linarith [one_lt_ratio hp he]) (euler_prod_pos S1 hS1_ge2)
  have hA2B2_eq : (A2 : ℚ) / (B2 : ℚ) =
      ((100 : ℚ) / 91) / (ratio p e * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1))) := by
    rw [hS1_div]; unfold ratio; dsimp only [A2, B2]; push_cast
    have h1p : (1 : ℚ) + (p : ℚ) ^ e ≠ 0 := by positivity
    have hσq : (σ 1 (p ^ e) : ℚ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
    have hX1 : ((∏ s ∈ S1, s : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun s hs => (hS s (hS1 hs)).1.pos).ne'
    have hY1 : ((∏ s ∈ S1, (s - 1) : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun s hs => by have := hS1_ge2 s hs; omega).ne'
    field_simp
  have hstage2_eq : ratio q f * ∏ s ∈ S \ S1, ((s : ℚ) / ((s : ℚ) - 1)) = (A2 : ℚ) / (B2 : ℚ) := by
    rw [hA2B2_eq, eq_div_iff hP1_pos.ne']
    rw [hprod_S_split] at heq
    linarith
  have hB2_lt_A2 : B2 < A2 := by
    have hgt1 : (1 : ℚ) < (A2 : ℚ) / (B2 : ℚ) := by
      rw [← hstage2_eq]
      have h1 : 1 < ratio q f := one_lt_ratio hq hf
      have h2 : 1 ≤ ∏ s ∈ S \ S1, ((s : ℚ) / ((s : ℚ) - 1)) :=
        euler_prod_ge_one _ fun s hs => hS_ge2 s (Finset.mem_sdiff.1 hs).1
      nlinarith
    have hB2q : (0 : ℚ) < (B2 : ℚ) := by exact_mod_cast hB2_pos
    rw [one_lt_div hB2q] at hgt1
    exact_mod_cast hgt1
  refine ⟨hA2_pos, hB2_pos, hB2_lt_A2, hstage2_eq, ?_⟩
  intro U hU heqU
  rw [hA2B2_eq, eq_div_iff hP1_pos.ne'] at heqU
  have hdisj : Disjoint S1 U := by
    rw [Finset.disjoint_left]
    intro x hx1 hxU
    rcases Finset.mem_insert.1 (hU hxU) with rfl | hx_sd
    · exact hqS (hS1 hx1)
    · exact (Finset.mem_sdiff.1 hx_sd).2 hx1
  have hF1_eq : ratio p e * ∏ x ∈ S1 ∪ U, ((x : ℚ) / ((x : ℚ) - 1)) = (100 : ℚ) / 91 := by
    rw [Finset.prod_union hdisj]; linarith
  by_cases hne : (S1 ∪ U).Nonempty
  · have hSU_prop : ∀ x ∈ S1 ∪ U, x.Prime ∧ x ≠ 2 := by
      intro x hx
      rcases Finset.mem_union.1 hx with hx1 | hxU
      · have := hS x (hS1 hx1); exact ⟨this.1, by omega⟩
      · rcases Finset.mem_insert.1 (hU hxU) with rfl | hx_sd
        · exact ⟨hq, by omega⟩
        · have := hS x (Finset.mem_sdiff.1 hx_sd).1; exact ⟨this.1, by omega⟩
    have hp_not_SU : p ∉ S1 ∪ U := by
      intro hp_mem
      rcases Finset.mem_union.1 hp_mem with hp1 | hpU
      · exact hpS (hS1 hp1)
      · rcases Finset.mem_insert.1 (hU hpU) with h | hp_sd
        · exact hpq h
        · exact hpS (Finset.mem_sdiff.1 hp_sd).1
    exact no_inf_F1_target_100_91 hp hp5 he hne hSU_prop hp_not_SU (by simpa using hF1_eq)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.prod_empty, mul_one] at hF1_eq
    exact ratio_ne_100_91 hp hp5 he hF1_eq

private lemma real_log_100_91_ge : (9 : ℝ) / 100 ≤ Real.log ((100 : ℝ) / 91) := by
  have h := log_div_ge_sub_div (a := (100 : ℝ)) (b := (91 : ℝ)) (by norm_num) (by norm_num)
  linarith

private lemma inf_F2_prime_lower_bounds {p q e f : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf3 : 3 ≤ f)
    (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91) :
    13 ≤ q ∧ (∀ s ∈ S, 13 ≤ s) ∧ 11 ≤ p ∧ ((p = 11 ∧ e = 2) ∨ 13 ≤ p) := by
  have hrat_p_gt1 : 1 < ratio p e := one_lt_ratio hp he
  have hrat_q_gt1 : 1 < ratio q f := one_lt_ratio hq (by omega)
  have hS_ge1 : 1 ≤ ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) :=
    euler_prod_ge_one S fun s hs => by have := (hS s hs).2; omega
  have hpq_gt1 : 1 < ratio p e * ratio q f := by nlinarith
  have hrat_p_lt : ratio p e < (100 : ℚ) / 91 := by
    have h1 : ratio p e < ratio p e * ratio q f := by nlinarith
    have h2 : ratio p e * ratio q f ≤ ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) :=
      le_mul_of_one_le_right (by linarith) hS_ge1
    linarith
  have hrat_q_lt : ratio q f < (100 : ℚ) / 91 := by
    have h1 : ratio q f < ratio p e * ratio q f := by nlinarith
    have h2 : ratio p e * ratio q f ≤ ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) :=
      le_mul_of_one_le_right (by linarith) hS_ge1
    linarith
  have hS_lt : ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) < (100 : ℚ) / 91 := by
    have h1 : ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) <
        (ratio p e * ratio q f) * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) := by nlinarith
    linarith
  have hq13 : 13 ≤ q := by
    by_contra hlt
    have hcases : q = 5 ∨ q = 7 ∨ q = 11 := by
      interval_cases q <;> norm_num at hq <;> simp_all
    rcases hcases with rfl | rfl | rfl
    · have h1 := ratio_mono hq (by omega : 2 ≤ f)
      have h2 : ratio 5 2 = 31 / 26 := by rw [ratio_val hq]; norm_num
      linarith
    · have h1 := ratio_mono hq (by omega : 2 ≤ f)
      have h2 : ratio 7 2 = 57 / 50 := by rw [ratio_val hq]; norm_num
      linarith
    · have h1 := ratio_mono hq hf3
      have h2 : ratio 11 3 = 1464 / 1332 := by rw [ratio_val hq]; norm_num
      linarith
  have hS13 : ∀ s ∈ S, 13 ≤ s := by
    intro s hs
    have hsp := (hS s hs).1
    have hs5 := (hS s hs).2
    have hle : (s : ℚ) / ((s : ℚ) - 1) ≤ ∏ t ∈ S, ((t : ℚ) / ((t : ℚ) - 1)) := by
      rw [← Finset.mul_prod_erase S _ hs]
      have h1 : 0 < (s : ℚ) / ((s : ℚ) - 1) := by
        have : (5 : ℚ) ≤ s := by exact_mod_cast hs5
        exact div_pos (by linarith) (by linarith)
      have h2 : 1 ≤ ∏ t ∈ S.erase s, ((t : ℚ) / ((t : ℚ) - 1)) :=
        euler_prod_ge_one _ fun t ht => by have := (hS t (Finset.mem_of_mem_erase ht)).2; omega
      exact le_mul_of_one_le_right h1.le h2
    have hlt_s : (s : ℚ) / ((s : ℚ) - 1) < (100 : ℚ) / 91 := lt_of_le_of_lt hle hS_lt
    have hs_q : (5 : ℚ) ≤ s := by exact_mod_cast hs5
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)] at hlt_s
    have hs12 : 12 ≤ s := by
      have : (11 : ℚ) < s := by linarith
      have : 11 < s := by exact_mod_cast this
      omega
    by_contra hlt13
    have : s = 12 := by omega
    subst this; norm_num at hsp
  have hp_disj : (p = 11 ∧ e = 2) ∨ 13 ≤ p := by
    by_cases h13 : 13 ≤ p
    · exact Or.inr h13
    · have hcases : p = 5 ∨ p = 7 ∨ p = 11 := by
        interval_cases p <;> norm_num at hp <;> simp_all
      rcases hcases with rfl | rfl | rfl
      · have h1 := ratio_mono hp he
        have h2 : ratio 5 2 = 31 / 26 := by rw [ratio_val hp]; norm_num
        linarith
      · have h1 := ratio_mono hp he
        have h2 : ratio 7 2 = 57 / 50 := by rw [ratio_val hp]; norm_num
        linarith
      · rcases eq_or_lt_of_le he with rfl | he3
        · exact Or.inl ⟨rfl, rfl⟩
        · have h1 := ratio_mono hp (by omega : 3 ≤ e)
          have h2 : ratio 11 3 = 1464 / 1332 := by rw [ratio_val hp]; norm_num
          linarith
  have hp11 : 11 ≤ p := by rcases hp_disj with ⟨rfl, _⟩ | h13 <;> omega
  exact ⟨hq13, hS13, hp11, hp_disj⟩

private lemma real_pow_contradiction {a b : ℝ} {k : ℕ} (_ha : 0 ≤ a) (hb : 0 ≤ b)
    (_hk : 1 ≤ k) (hba : b < a) (hlt : a ^ k < b ^ k) : False := by
  have hle : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hba.le k
  linarith only [hle, hlt]

private lemma inf_F2_case3 {p q e f n Yn : ℕ} {S Pref : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91)
    (hf_big : 16 * 2 ^ S.card - 1 ≤ f) (h2K_ge2 : 2 ≤ 2 ^ S.card)
    (hq13 : 13 ≤ q) (hS13 : ∀ s ∈ S, 13 ≤ s) (hp11 : 11 ≤ p)
    (hn_le : n ≤ S.card + 2) (hYn_pos : 0 < Yn)
    (hYn_bound : (Yn : ℝ) < (1 / 100 : ℝ) * ((80000 : ℝ) / 9) ^ (2 ^ (n - 1)))
    (hPref_sub : Pref ⊆ insert p (insert q S)) (hPref_card : Pref.card = n)
    (hYn_eq_Pref : Yn = ∏ x ∈ Pref, (x - 1))
    (hPn_gap_lower : (1 : ℚ) / (91 * (Yn : ℚ)) ≤
      ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) - (100 : ℚ) / 91)
    (hPn_upper : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) < ((100 : ℚ) / 91) * ((13 : ℚ) / 12))
    (hpP : p ∈ Pref) (hqP : q ∈ Pref) : False := by
  set K := S.card with hK_def
  set M : ℝ := (80000 : ℝ) / 9
  have hM_ge1 : (1 : ℝ) ≤ M := by dsimp only [M]; norm_num
  set S1 := (Pref.erase p).erase q
  have hq_in_ep : q ∈ Pref.erase p := Finset.mem_erase.2 ⟨hpq.symm, hqP⟩
  have hS1_sub : S1 ⊆ S := by
    intro x hx
    have hxq : x ≠ q := (Finset.mem_erase.1 hx).1
    have hxp : x ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).1
    have hxP : x ∈ Pref := (Finset.mem_erase.1 (Finset.mem_erase.1 hx).2).2
    rcases Finset.mem_insert.1 (hPref_sub hxP) with rfl | hx1
    · exact absurd rfl hxp
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · exact absurd rfl hxq
      · exact hx2
  have hS1_card : S1.card = n - 2 := by
    rw [Finset.card_erase_of_mem hq_in_ep, Finset.card_erase_of_mem hpP, hPref_card]; omega
  have hn2 : 2 ≤ n := by
    have h2 : ({p, q} : Finset ℕ) ⊆ Pref := by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx1
      · exact hpP
      · rw [Finset.mem_singleton.1 hx1]; exact hqP
    have hcard2 : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
    have := Finset.card_le_card h2
    omega
  set P_S1 : ℚ := ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1))
  have hPn_split : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) =
      ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) * P_S1 := by
    rw [← Finset.mul_prod_erase Pref _ hpP, ← Finset.mul_prod_erase (Pref.erase p) _ hq_in_ep,
        mul_assoc]
  have h100_ge : ratio p e * ratio q f * P_S1 ≤ (100 : ℚ) / 91 := by
    rw [← heq]
    have hrat_pos : 0 < ratio p e * ratio q f :=
      mul_pos (by linarith [one_lt_ratio hp he]) (by linarith [one_lt_ratio hq hf])
    exact mul_le_mul_of_nonneg_left
      (euler_prod_mono_subset hS1_sub fun s hs => by have := (hS s hs).2; omega) hrat_pos.le
  have hlp_pos : (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
    have : (11 : ℚ) ≤ p := by exact_mod_cast hp11
    exact div_pos (by linarith) (by linarith)
  have hlq_pos : (0 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) := by
    have : (13 : ℚ) ≤ q := by exact_mod_cast hq13
    exact div_pos (by linarith) (by linarith)
  have hPS1_pos : (0 : ℚ) < P_S1 := euler_prod_pos S1 fun s hs => by have := (hS s (hS1_sub hs)).2; omega
  have hrel_p : ((p : ℚ) / ((p : ℚ) - 1) - ratio p e) / ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) := by
    rw [ratio_gap_eq hp]
    have hp11_q : (11 : ℚ) ≤ p := by exact_mod_cast hp11
    have hsub : (p : ℚ) - 1 ≠ 0 := by linarith
    have hpe1 : (0 : ℚ) < (p : ℚ) ^ e + 1 := by positivity
    have hsimp : ((p : ℚ) + 1) / (((p : ℚ) - 1) * ((p : ℚ) ^ e + 1)) / ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p : ℚ) + 1) / ((p : ℚ) * ((p : ℚ) ^ e + 1)) := by field_simp
    rw [hsimp, div_le_div_iff₀ (mul_pos (by linarith) hpe1) hpe1]
    nlinarith only [hp11_q, hpe1]
  have hrel_q : ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) / ((q : ℚ) / ((q : ℚ) - 1)) ≤
      ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1) := by
    rw [ratio_gap_eq hq]
    have hq13_q : (13 : ℚ) ≤ q := by exact_mod_cast hq13
    have hsub : (q : ℚ) - 1 ≠ 0 := by linarith
    have hqf1 : (0 : ℚ) < (q : ℚ) ^ f + 1 := by positivity
    have hsimp : ((q : ℚ) + 1) / (((q : ℚ) - 1) * ((q : ℚ) ^ f + 1)) / ((q : ℚ) / ((q : ℚ) - 1)) =
        ((q : ℚ) + 1) / ((q : ℚ) * ((q : ℚ) ^ f + 1)) := by field_simp
    rw [hsimp, div_le_div_iff₀ (mul_pos (by linarith) hqf1) hqf1]
    nlinarith only [hq13_q, hqf1]
  have hPref_ge2 : ∀ x ∈ Pref, 2 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.1 (hPref_sub hx) with rfl | hx1
    · omega
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · omega
      · have := (hS x hx2).2; omega
  have hgap3_upper : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) - (100 : ℚ) / 91 <
      (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) + ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1)) *
        (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) := by
    set lp := (p : ℚ) / ((p : ℚ) - 1)
    set lq := (q : ℚ) / ((q : ℚ) - 1)
    have h1 : lp * lq - ratio p e * ratio q f ≤
        ((lp - ratio p e) / lp + (lq - ratio q f) / lq) * (lp * lq) := by
      have hid : ((lp - ratio p e) / lp + (lq - ratio q f) / lq) * (lp * lq) -
          (lp * lq - ratio p e * ratio q f) = (lp - ratio p e) * (lq - ratio q f) := by
        field_simp; ring
      have hnn : 0 ≤ (lp - ratio p e) * (lq - ratio q f) :=
        mul_nonneg (sub_nonneg.2 (ratio_lt_limit hp e).le) (sub_nonneg.2 (ratio_lt_limit hq f).le)
      linarith only [hid, hnn]
    have hsum_pos : (0 : ℚ) < ((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) +
        ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1) := by positivity
    calc ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) - (100 : ℚ) / 91
        ≤ (lp * lq - ratio p e * ratio q f) * P_S1 := by rw [hPn_split]; linarith only [h100_ge]
      _ ≤ (((lp - ratio p e) / lp + (lq - ratio q f) / lq) * (lp * lq)) * P_S1 :=
          mul_le_mul_of_nonneg_right h1 hPS1_pos.le
      _ = ((lp - ratio p e) / lp + (lq - ratio q f) / lq) * ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) := by
          rw [hPn_split]; ring
      _ ≤ (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) + ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1)) *
            ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right (add_le_add hrel_p hrel_q) (euler_prod_pos Pref hPref_ge2).le
      _ < (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) + ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1)) *
            (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) :=
          mul_lt_mul_of_pos_left hPn_upper hsum_pos
  rcases le_or_gt (p ^ e) (q ^ f) with hpe_le | hqf_lt
  · -- Case 3a: p^e ≤ q^f ⇒ 1 + p^e < (2600 / 11) * Yn
    have hpe_lt_Yn : ((1 + p ^ e : ℕ) : ℝ) < (2600 / 11 : ℝ) * (Yn : ℝ) := by
      have hq_le : ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1) ≤ ((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (p : ℚ) ^ e ≤ (q : ℚ) ^ f := by exact_mod_cast hpe_le
        linarith
      have hlt_q : (1 : ℚ) / (91 * (Yn : ℚ)) <
          (2 * (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) := by
        have h1 := lt_of_le_of_lt hPn_gap_lower hgap3_upper
        have h2 : (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) + ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1)) *
            (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) ≤
            (2 * (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hq_le]) (by norm_num)
        linarith only [h1, h2]
      have hsimp : (2 * (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) =
          (2600 / 11 : ℚ) / (91 * ((p : ℚ) ^ e + 1)) := by field_simp; ring
      rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_q
      have hpe_q : ((1 + p ^ e : ℕ) : ℚ) < (2600 / 11 : ℚ) * (Yn : ℚ) := by
        push_cast; linarith only [hlt_q]
      have hpe_r : (((1 + p ^ e : ℕ) : ℚ) : ℝ) < (((2600 / 11 : ℚ) * (Yn : ℚ)) : ℝ) := by
        exact_mod_cast hpe_q
      simpa using hpe_r
    obtain ⟨hA2_pos, hB2_pos, hB2_lt, hst2_eq, hst2_nondeg⟩ :=
      stage2_residual_setup hp hp5 he hq hq5 hf hpq hS hpS hqS hS1_sub heq
    set A2 : ℕ := 100 * (1 + p ^ e) * ∏ s ∈ S1, (s - 1)
    set St := S \ S1
    set r := St.card
    have hr_eq : r = K + 2 - n := by
      dsimp only [r, St]; rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS1_sub, hS1_card, hK_def]; omega
    have hr_le_K : r ≤ K := by omega
    have h2r_le_f : 2 ^ r ≤ f := by
      have : 2 ^ r ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hr_le_K
      omega
    have hqSt : q ∉ St := fun h => hqS (Finset.mem_sdiff.1 h).1
    have hSt_prop : ∀ s ∈ St, s.Prime ∧ 13 ≤ s := fun s hs =>
      ⟨(hS s (Finset.mem_sdiff.1 hs).1).1, hS13 s (Finset.mem_sdiff.1 hs).1⟩
    have hst2 := stage2_NM_r hq hq13 hf hA2_pos hB2_pos hB2_lt hSt_prop hqSt hst2_eq hst2_nondeg h2r_le_f
    have hYn_split : Yn = (p - 1) * (q - 1) * ∏ s ∈ S1, (s - 1) := by
      rw [hYn_eq_Pref, ← Finset.mul_prod_erase Pref _ hpP,
          ← Finset.mul_prod_erase (Pref.erase p) _ hq_in_ep, mul_assoc]
    have hYS1_le : ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) ≤ (Yn : ℝ) / 120 := by
      have h120 : 120 * ∏ s ∈ S1, (s - 1) ≤ Yn := by
        rw [hYn_split]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega : 10 ≤ p - 1) (by omega : 12 ≤ q - 1))
      have h120_r : (120 : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) ≤ (Yn : ℝ) := by exact_mod_cast h120
      linarith only [h120_r]
    have h4A2_lt : 4 * (A2 : ℝ) < ((2 : ℝ) / 25) * M ^ (2 ^ n) := by
      have hA2_cast : (A2 : ℝ) = 100 * ((1 + p ^ e : ℕ) : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) := by
        simp only [A2, Nat.cast_mul, Nat.cast_ofNat]
      have hYn_sq : (Yn : ℝ) ^ 2 < ((1 / 100 : ℝ) * M ^ (2 ^ (n - 1))) ^ 2 :=
        pow_lt_pow_left₀ hYn_bound (Nat.cast_nonneg _) (by norm_num : 2 ≠ 0)
      have hsq_eq : ((1 / 100 : ℝ) * M ^ (2 ^ (n - 1))) ^ 2 = (1 / 10000 : ℝ) * M ^ (2 ^ n) := by
        rw [mul_pow, ← pow_mul, mul_comm (2 ^ (n - 1)) 2, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
        norm_num
      rw [hsq_eq] at hYn_sq
      have hpos_pe : (0 : ℝ) < ((1 + p ^ e : ℕ) : ℝ) := by positivity
      have hYn_pos_r : (0 : ℝ) < (Yn : ℝ) := by exact_mod_cast hYn_pos
      calc 4 * (A2 : ℝ)
          = 400 * ((1 + p ^ e : ℕ) : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) := by rw [hA2_cast]; ring
        _ ≤ 400 * ((1 + p ^ e : ℕ) : ℝ) * ((Yn : ℝ) / 120) :=
            mul_le_mul_of_nonneg_left hYS1_le (by positivity)
        _ < 400 * ((2600 / 11 : ℝ) * (Yn : ℝ)) * ((Yn : ℝ) / 120) := by
            have h1 : 400 * ((1 + p ^ e : ℕ) : ℝ) < 400 * ((2600 / 11 : ℝ) * (Yn : ℝ)) :=
              mul_lt_mul_of_pos_left hpe_lt_Yn (by norm_num)
            exact mul_lt_mul_of_pos_right h1 (by positivity)
        _ = (26000 / 33 : ℝ) * (Yn : ℝ) ^ 2 := by ring
        _ < (26000 / 33 : ℝ) * ((1 / 10000 : ℝ) * M ^ (2 ^ n)) :=
            mul_lt_mul_of_pos_left hYn_sq (by norm_num)
        _ = (26 / 330 : ℝ) * M ^ (2 ^ n) := by ring
        _ ≤ ((2 : ℝ) / 25) * M ^ (2 ^ n) := by
            have hM_pos : (0 : ℝ) ≤ M ^ (2 ^ n) := by positivity
            nlinarith only [hM_pos]
    have hpow_comb : (4 * (A2 : ℝ)) ^ (2 ^ r) < (((2 : ℝ) / 25) ^ (2 ^ r)) * M ^ (4 * 2 ^ K) := by
      have h1 := pow_lt_pow_left₀ h4A2_lt (by positivity) (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))
      have hrhs : (((2 : ℝ) / 25) * M ^ (2 ^ n)) ^ (2 ^ r) =
          (((2 : ℝ) / 25) ^ (2 ^ r)) * M ^ (4 * 2 ^ K) := by
        rw [mul_pow, ← pow_mul]
        have hexp : 2 ^ n * 2 ^ r = 4 * 2 ^ K := by
          rw [← pow_add, show n + r = K + 2 by omega, pow_add]; norm_num; ring
        rw [hexp]
      rwa [hrhs] at h1
    have hcoeff_le : 3 * ((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 25) ^ (2 ^ r) ≤ 6 / 25 := by
      rcases Nat.eq_zero_or_pos r with hr0 | hr_pos
      · rw [hr0]; norm_num
      · have hr_le_2r : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
        have h13_le : ((13 : ℝ) / 12) ^ r ≤ ((13 : ℝ) / 12) ^ (2 ^ r) :=
          pow_le_pow_right₀ (by norm_num) hr_le_2r
        have h2r_ge2 : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr_pos
        have hprod_le : ((13 : ℝ) / 12) ^ (2 ^ r) * ((2 : ℝ) / 25) ^ (2 ^ r) ≤ ((13 : ℝ) / 150) ^ 2 := by
          rw [← mul_pow]
          have hval : (13 : ℝ) / 12 * ((2 : ℝ) / 25) = (13 : ℝ) / 150 := by norm_num
          rw [hval]
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h2r_ge2
        calc 3 * ((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 25) ^ (2 ^ r)
            ≤ 3 * ((13 : ℝ) / 12) ^ (2 ^ r) * ((2 : ℝ) / 25) ^ (2 ^ r) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left h13_le (by norm_num)
          _ = 3 * (((13 : ℝ) / 12) ^ (2 ^ r) * ((2 : ℝ) / 25) ^ (2 ^ r)) := by ring
          _ ≤ 3 * ((13 : ℝ) / 150) ^ 2 := mul_le_mul_of_nonneg_left hprod_le (by norm_num)
          _ ≤ 6 / 25 := by norm_num
    have hqf_bound : (q : ℝ) ^ (f - 2 ^ r) < (6 / 25 : ℝ) * M ^ (4 * 2 ^ K) := by
      have h1 : 3 * ((13 : ℝ) / 12) ^ r * (4 * (A2 : ℝ)) ^ (2 ^ r) <
          3 * ((13 : ℝ) / 12) ^ r * (((2 : ℝ) / 25) ^ (2 ^ r) * M ^ (4 * 2 ^ K)) :=
        mul_lt_mul_of_pos_left hpow_comb (by positivity)
      have h2 : 3 * ((13 : ℝ) / 12) ^ r * (((2 : ℝ) / 25) ^ (2 ^ r) * M ^ (4 * 2 ^ K)) ≤
          (6 / 25 : ℝ) * M ^ (4 * 2 ^ K) := by
        have hrew : 3 * ((13 : ℝ) / 12) ^ r * (((2 : ℝ) / 25) ^ (2 ^ r) * M ^ (4 * 2 ^ K)) =
            (3 * ((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 25) ^ (2 ^ r)) * M ^ (4 * 2 ^ K) := by ring
        rw [hrew]; exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
      linarith only [hst2, h1, h2]
    have hexp_ge : 15 * 2 ^ K - 1 ≤ f - 2 ^ r := by
      have : 2 ^ r ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hr_le_K
      omega
    have h13_lhs : ((13 : ℝ) ^ 15) ^ (2 ^ K) ≤ 13 * (q : ℝ) ^ (f - 2 ^ r) := by
      rw [← pow_mul]
      have h1 : (13 : ℝ) ^ (15 * 2 ^ K) = 13 * (13 : ℝ) ^ (15 * 2 ^ K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 15 * 2 ^ K), pow_succ']
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc (13 : ℝ) ^ (15 * 2 ^ K - 1)
          ≤ (13 : ℝ) ^ (f - 2 ^ r) := pow_le_pow_right₀ (by norm_num) hexp_ge
        _ ≤ (q : ℝ) ^ (f - 2 ^ r) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) _
    have h13_rhs : 13 * ((6 / 25 : ℝ) * M ^ (4 * 2 ^ K)) < (2 * M ^ 4) ^ (2 ^ K) := by
      rw [mul_pow, ← pow_mul]
      have h4_le : (4 : ℝ) ≤ (2 : ℝ) ^ (2 ^ K) := by
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (2 ^ K) := pow_le_pow_right₀ (by norm_num) h2K_ge2
      have hM4_pos : (0 : ℝ) < M ^ (4 * 2 ^ K) := by positivity
      calc 13 * ((6 / 25 : ℝ) * M ^ (4 * 2 ^ K))
          = (78 / 25 : ℝ) * M ^ (4 * 2 ^ K) := by ring
        _ < 4 * M ^ (4 * 2 ^ K) := by nlinarith only [hM4_pos]
        _ ≤ (2 : ℝ) ^ (2 ^ K) * M ^ (4 * 2 ^ K) := mul_le_mul_of_nonneg_right h4_le hM4_pos.le
    have hbase_kill : 2 * M ^ 4 < (13 : ℝ) ^ 15 := by dsimp only [M]; norm_num
    exact real_pow_contradiction (by positivity) (by positivity) (by omega) hbase_kill
      (lt_of_le_of_lt h13_lhs (lt_trans (mul_lt_mul_of_pos_left hqf_bound (by norm_num)) h13_rhs))
  · -- Case 3b: q^f < p^e ⇒ q^f < 3 * M ^ (2 ^ (K + 1))
    have hqf_lt_Yn : (q : ℝ) ^ f < (2600 / 11 : ℝ) * (Yn : ℝ) := by
      have hp_le : ((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) ≤ ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : (q : ℚ) ^ f ≤ (p : ℚ) ^ e := by exact_mod_cast hqf_lt.le
        linarith
      have hlt_q : (1 : ℚ) / (91 * (Yn : ℚ)) <
          (2 * (((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) := by
        have h1 := lt_of_le_of_lt hPn_gap_lower hgap3_upper
        have h2 : (((12 : ℚ) / 11) / ((p : ℚ) ^ e + 1) + ((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1)) *
            (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) ≤
            (2 * (((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) :=
          mul_le_mul_of_nonneg_right (by linarith only [hp_le]) (by norm_num)
        linarith only [h1, h2]
      have hsimp : (2 * (((12 : ℚ) / 11) / ((q : ℚ) ^ f + 1))) * (((100 : ℚ) / 91) * ((13 : ℚ) / 12)) =
          (2600 / 11 : ℚ) / (91 * ((q : ℚ) ^ f + 1)) := by field_simp; ring
      rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)] at hlt_q
      have hqf_q : (q : ℚ) ^ f < (2600 / 11 : ℚ) * (Yn : ℚ) := by linarith only [hlt_q]
      have hqf_r : (((q : ℚ) ^ f : ℚ) : ℝ) < (((2600 / 11 : ℚ) * (Yn : ℚ)) : ℝ) := by
        exact_mod_cast hqf_q
      simpa using hqf_r
    have hqf_M : (q : ℝ) ^ f < 3 * (M ^ 2) ^ (2 ^ K) := by
      have hYn_le : (Yn : ℝ) < (1 / 100 : ℝ) * (M ^ 2) ^ (2 ^ K) := by
        have hpow : M ^ (2 ^ (n - 1)) ≤ (M ^ 2) ^ (2 ^ K) := by
          rw [← pow_mul, mul_comm 2, ← pow_succ]
          exact pow_le_pow_right₀ hM_ge1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 100)
        linarith only [hYn_bound, hmul]
      have hM_pos : (0 : ℝ) < (M ^ 2) ^ (2 ^ K) := by positivity
      calc (q : ℝ) ^ f < (2600 / 11 : ℝ) * (Yn : ℝ) := hqf_lt_Yn
        _ < (2600 / 11 : ℝ) * ((1 / 100 : ℝ) * (M ^ 2) ^ (2 ^ K)) :=
            mul_lt_mul_of_pos_left hYn_le (by norm_num)
        _ = (26 / 11 : ℝ) * (M ^ 2) ^ (2 ^ K) := by ring
        _ < 3 * (M ^ 2) ^ (2 ^ K) := mul_lt_mul_of_pos_right (by norm_num) hM_pos
    have h13_lhs : ((13 : ℝ) ^ 16) ^ (2 ^ K) ≤ 13 * (q : ℝ) ^ f := by
      rw [← pow_mul]
      have h1 : (13 : ℝ) ^ (16 * 2 ^ K) = 13 * (13 : ℝ) ^ (16 * 2 ^ K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 16 * 2 ^ K), pow_succ']
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc (13 : ℝ) ^ (16 * 2 ^ K - 1)
          ≤ (13 : ℝ) ^ f := pow_le_pow_right₀ (by norm_num) hf_big
        _ ≤ (q : ℝ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) _
    have h13_rhs : 13 * (3 * (M ^ 2) ^ (2 ^ K)) < (7 * M ^ 2) ^ (2 ^ K) := by
      rw [mul_pow]
      have h7_ge : (49 : ℝ) ≤ (7 : ℝ) ^ (2 ^ K) := by
        calc (49 : ℝ) = (7 : ℝ) ^ 2 := by norm_num
          _ ≤ (7 : ℝ) ^ (2 ^ K) := pow_le_pow_right₀ (by norm_num) h2K_ge2
      have hM_pos : (0 : ℝ) < (M ^ 2) ^ (2 ^ K) := by positivity
      nlinarith only [h7_ge, hM_pos]
    have hbase_kill : 7 * M ^ 2 < (13 : ℝ) ^ 16 := by dsimp only [M]; norm_num
    exact real_pow_contradiction (by positivity) (by positivity) (by omega) hbase_kill
      (lt_of_le_of_lt h13_lhs (lt_trans (mul_lt_mul_of_pos_left hqf_M (by norm_num)) h13_rhs))

private lemma inf_F2_case2a {p q e f n Yn : ℕ} {S Pref : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91)
    (hf_big : 16 * 2 ^ S.card - 1 ≤ f) (h2K_ge2 : 2 ≤ 2 ^ S.card) (hf31 : 31 ≤ f)
    (hq13 : 13 ≤ q) (hS13 : ∀ s ∈ S, 13 ≤ s) (hp11 : 11 ≤ p)
    (hp_disj : (p = 11 ∧ e = 2) ∨ 13 ≤ p)
    (hn1 : 1 ≤ n)
    (hYn_bound : (Yn : ℝ) < (1 / 100 : ℝ) * ((80000 : ℝ) / 9) ^ (2 ^ (n - 1)))
    (hPref_sub : Pref ⊆ insert p (insert q S)) (hPref_card : Pref.card = n)
    (hYn_eq_Pref : Yn = ∏ x ∈ Pref, (x - 1))
    (hPn_gt : (100 : ℚ) / 91 < ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)))
    (hpP : p ∈ Pref) (hqP : q ∉ Pref) (hnot11 : 2 ≤ n → p ≠ 11) : False := by
  set K := S.card with hK_def
  set M : ℝ := (80000 : ℝ) / 9
  set S1 := Pref.erase p
  have hS1_sub : S1 ⊆ S := by
    intro x hx
    have hxp : x ≠ p := (Finset.mem_erase.1 hx).1
    have hxP : x ∈ Pref := (Finset.mem_erase.1 hx).2
    rcases Finset.mem_insert.1 (hPref_sub hxP) with rfl | hx1
    · exact absurd rfl hxp
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · exact absurd hxP hqP
      · exact hx2
  have hS1_card : S1.card = n - 1 := by rw [Finset.card_erase_of_mem hpP, hPref_card]
  have hn_le_K1 : n ≤ K + 1 := by have := Finset.card_le_card hS1_sub; omega
  obtain ⟨hA2_pos, hB2_pos, hB2_lt, hst2_eq, hst2_nondeg⟩ :=
    stage2_residual_setup hp hp5 he hq hq5 hf hpq hS hpS hqS hS1_sub heq
  set A2 : ℕ := 100 * (1 + p ^ e) * ∏ s ∈ S1, (s - 1)
  set St := S \ S1
  set r := St.card
  have hr_eq : r = K + 1 - n := by
    dsimp only [r, St]; rw [Finset.card_sdiff, Finset.inter_eq_left.2 hS1_sub, hS1_card, hK_def]; omega
  have hr_le_K : r ≤ K := by omega
  have h2r_le_f : 2 ^ r ≤ f := by
    have : 2 ^ r ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hr_le_K
    omega
  have hqSt : q ∉ St := fun h => hqS (Finset.mem_sdiff.1 h).1
  have hSt_prop : ∀ s ∈ St, s.Prime ∧ 13 ≤ s := fun s hs =>
    ⟨(hS s (Finset.mem_sdiff.1 hs).1).1, hS13 s (Finset.mem_sdiff.1 hs).1⟩
  have hst2 := stage2_NM_r hq hq13 hf hA2_pos hB2_pos hB2_lt hSt_prop hqSt hst2_eq hst2_nondeg h2r_le_f
  rcases eq_or_lt_of_le hn1 with hn_eq1 | hn2
  · -- Case 2a-i: n = 1 ⇒ Pref = {p}, S1 = ∅, r = K, p = 11, e = 2, A2 = 12200
    have hS1_empty : S1 = ∅ := Finset.card_eq_zero.1 (by omega)
    have hPref_eq : Pref = {p} := by
      ext x; constructor
      · intro hx
        by_cases hxp : x = p
        · exact Finset.mem_singleton.2 hxp
        · have : x ∈ S1 := Finset.mem_erase.2 ⟨hxp, hx⟩
          rw [hS1_empty] at this; exact absurd this (Finset.notMem_empty x)
      · intro hx; rw [Finset.mem_singleton.1 hx]; exact hpP
    have hp_gt : (100 : ℚ) / 91 < (p : ℚ) / ((p : ℚ) - 1) := by
      rw [hPref_eq, Finset.prod_singleton] at hPn_gt; exact hPn_gt
    have hp_le11 : p ≤ 11 := by
      have hp11_q : (11 : ℚ) ≤ p := by exact_mod_cast hp11
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)] at hp_gt
      have : (p : ℚ) < 12 := by linarith
      have : p < 12 := by exact_mod_cast this
      omega
    have hpe_11_2 : p = 11 ∧ e = 2 := by
      rcases hp_disj with h | h13
      · exact h
      · omega
    have hA2_eq : A2 = 12200 := by
      dsimp only [A2]; rw [hS1_empty, Finset.prod_empty, mul_one, hpe_11_2.1, hpe_11_2.2]; norm_num
    have hr_K : St.card = K := by change r = K; omega
    rw [hA2_eq, hr_K] at hst2
    have h13_lhs : ((13 : ℝ) ^ 15) ^ (2 ^ K) ≤ 13 * (q : ℝ) ^ (f - 2 ^ K) := by
      rw [← pow_mul]
      have h1 : (13 : ℝ) ^ (15 * 2 ^ K) = 13 * (13 : ℝ) ^ (15 * 2 ^ K - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 15 * 2 ^ K), pow_succ']
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc (13 : ℝ) ^ (15 * 2 ^ K - 1)
          ≤ (13 : ℝ) ^ (f - 2 ^ K) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ (q : ℝ) ^ (f - 2 ^ K) := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) _
    have h13_rhs : 13 * (3 * ((13 : ℝ) / 12) ^ K * (4 * (12200 : ℝ)) ^ (2 ^ K)) <
        (7 * ((13 : ℝ) / 12) * 48800) ^ (2 ^ K) := by
      have hK_le : K ≤ 2 ^ K := Nat.le_of_lt Nat.lt_two_pow_self
      have h13_le : ((13 : ℝ) / 12) ^ K ≤ ((13 : ℝ) / 12) ^ (2 ^ K) :=
        pow_le_pow_right₀ (by norm_num) hK_le
      have h7_ge : (49 : ℝ) ≤ (7 : ℝ) ^ (2 ^ K) := by
        calc (49 : ℝ) = (7 : ℝ) ^ 2 := by norm_num
          _ ≤ (7 : ℝ) ^ (2 ^ K) := pow_le_pow_right₀ (by norm_num) h2K_ge2
      have hrew : (7 * ((13 : ℝ) / 12) * 48800) ^ (2 ^ K) =
          (7 : ℝ) ^ (2 ^ K) * (((13 : ℝ) / 12) ^ (2 ^ K) * (4 * (12200 : ℝ)) ^ (2 ^ K)) := by
        rw [mul_pow, mul_pow]; norm_num; ring
      rw [hrew]
      have hpos_b : (0 : ℝ) < ((13 : ℝ) / 12) ^ (2 ^ K) * (4 * (12200 : ℝ)) ^ (2 ^ K) := by positivity
      calc 13 * (3 * ((13 : ℝ) / 12) ^ K * (4 * (12200 : ℝ)) ^ (2 ^ K))
          ≤ 39 * (((13 : ℝ) / 12) ^ (2 ^ K) * (4 * (12200 : ℝ)) ^ (2 ^ K)) := by
            have hmul := mul_le_mul_of_nonneg_right h13_le (by positivity : (0 : ℝ) ≤ (4 * (12200 : ℝ)) ^ (2 ^ K))
            linarith only [hmul]
        _ < 49 * (((13 : ℝ) / 12) ^ (2 ^ K) * (4 * (12200 : ℝ)) ^ (2 ^ K)) := by nlinarith only [hpos_b]
        _ ≤ (7 : ℝ) ^ (2 ^ K) * (((13 : ℝ) / 12) ^ (2 ^ K) * (4 * (12200 : ℝ)) ^ (2 ^ K)) :=
            mul_le_mul_of_nonneg_right h7_ge hpos_b.le
    have hbase_kill : 7 * ((13 : ℝ) / 12) * 48800 < (13 : ℝ) ^ 15 := by norm_num
    exact real_pow_contradiction (by positivity) (by positivity) (by omega) hbase_kill
      (lt_of_le_of_lt h13_lhs (lt_trans (mul_lt_mul_of_pos_left hst2 (by norm_num)) h13_rhs))
  · -- Case 2a-ii: n ≥ 2 ⇒ p ≥ 13, p^e < 2 * q, 4 * A2 < (2/3) * p^e * M^(2^(n-1))
    have hp13 : 13 ≤ p := by
      rcases hp_disj with ⟨hp11_eq, _⟩ | h13
      · exact absurd hp11_eq (hnot11 (by omega))
      · exact h13
    have hpe_lt_2q : (p : ℝ) ^ e < 2 * (q : ℝ) := by
      have hPn_split : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) =
          ((p : ℚ) / ((p : ℚ) - 1)) * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase Pref _ hpP]
      have h100_ge : ratio p e * ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) ≤ (100 : ℚ) / 91 := by
        rw [← heq]
        have hrat_pos : 0 < ratio p e * ratio q f :=
          mul_pos (by linarith [one_lt_ratio hp he]) (by linarith [one_lt_ratio hq hf])
        exact mul_le_mul_of_nonneg_left
          (euler_prod_mono_subset hS1_sub fun s hs => by have := (hS s hs).2; omega) hrat_pos.le
      have hPS1_pos : (0 : ℚ) < ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) :=
        euler_prod_pos S1 fun s hs => by have := (hS s (hS1_sub hs)).2; omega
      have hprod_lt : ratio p e * ratio q f < (p : ℚ) / ((p : ℚ) - 1) := by
        have h1 : ratio p e * ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) <
            ((p : ℚ) / ((p : ℚ) - 1)) * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
          rw [← hPn_split]; exact lt_of_le_of_lt h100_ge hPn_gt
        exact lt_of_mul_lt_mul_right h1 hPS1_pos.le
      have hq_inv : 1 + 1 / (q : ℚ) < ratio q f := one_add_inv_lt_ratio hq (by omega)
      have hrat_p_gt1 : 1 < ratio p e := one_lt_ratio hp he
      have hinv_lt_gap : 1 / (q : ℚ) < (p : ℚ) / ((p : ℚ) - 1) - ratio p e := by
        have h1 : ratio p e * (1 + 1 / (q : ℚ)) < ratio p e * ratio q f :=
          mul_lt_mul_of_pos_left hq_inv (by linarith only [hrat_p_gt1])
        have h2 : 1 / (q : ℚ) < ratio p e * (1 / (q : ℚ)) := by
          have hq_inv_pos : (0 : ℚ) < 1 / (q : ℚ) := by positivity
          nlinarith only [hrat_p_gt1, hq_inv_pos]
        linarith only [hprod_lt, h1, h2]
      have hgap_lt : (p : ℚ) / ((p : ℚ) - 1) - ratio p e < 2 / (p : ℚ) ^ e := by
        rw [ratio_gap_eq hp]
        have hp13_q : (13 : ℚ) ≤ p := by exact_mod_cast hp13
        have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
        rw [div_lt_div_iff₀ (mul_pos (by linarith only [hp13_q]) (by positivity)) hpe_pos]
        nlinarith only [hp13_q, hpe_pos]
      have hlt_q : (1 : ℚ) / (q : ℚ) < 2 / (p : ℚ) ^ e := lt_trans hinv_lt_gap hgap_lt
      have hq_pos : (0 : ℚ) < q := by positivity
      have hpe_pos : (0 : ℚ) < (p : ℚ) ^ e := by positivity
      rw [div_lt_div_iff₀ hq_pos hpe_pos] at hlt_q
      have hlt_q' : (p : ℚ) ^ e < 2 * (q : ℚ) := by linarith only [hlt_q]
      have hlt_r : (((p : ℚ) ^ e : ℚ) : ℝ) < ((2 * (q : ℚ) : ℚ) : ℝ) := by exact_mod_cast hlt_q'
      simpa using hlt_r
    have hYn_split : Yn = (p - 1) * ∏ s ∈ S1, (s - 1) := by
      rw [hYn_eq_Pref, ← Finset.mul_prod_erase Pref _ hpP]
    have hYS1_le : ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) ≤ (Yn : ℝ) / 12 := by
      have h12 : 12 * ∏ s ∈ S1, (s - 1) ≤ Yn := by
        rw [hYn_split]; exact Nat.mul_le_mul_right _ (by omega)
      have h12_r : (12 : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) ≤ (Yn : ℝ) := by exact_mod_cast h12
      linarith only [h12_r]
    have hpe_ge169 : (169 : ℝ) ≤ (p : ℝ) ^ e := by
      have h1 : 169 ≤ p ^ e := by
        calc 169 = 13 ^ 2 := by norm_num
          _ ≤ 13 ^ e := Nat.pow_le_pow_right (by norm_num) he
          _ ≤ p ^ e := Nat.pow_le_pow_left hp13 e
      exact_mod_cast h1
    have h4A2_lt : 4 * (A2 : ℝ) < ((2 : ℝ) / 3) * (p : ℝ) ^ e * M ^ (2 ^ (n - 1)) := by
      have hA2_cast : (A2 : ℝ) = 100 * ((1 + p ^ e : ℕ) : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) := by
        simp only [A2, Nat.cast_mul, Nat.cast_ofNat]
      have h1pe_le : ((1 + p ^ e : ℕ) : ℝ) ≤ 2 * (p : ℝ) ^ e := by
        push_cast; linarith only [hpe_ge169]
      calc 4 * (A2 : ℝ)
          = 400 * ((1 + p ^ e : ℕ) : ℝ) * ((∏ s ∈ S1, (s - 1) : ℕ) : ℝ) := by rw [hA2_cast]; ring
        _ ≤ 400 * (2 * (p : ℝ) ^ e) * ((Yn : ℝ) / 12) := by
            apply mul_le_mul _ hYS1_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left h1pe_le (by norm_num)
        _ = (200 / 3 : ℝ) * (p : ℝ) ^ e * (Yn : ℝ) := by ring
        _ < (200 / 3 : ℝ) * (p : ℝ) ^ e * ((1 / 100 : ℝ) * M ^ (2 ^ (n - 1))) :=
            mul_lt_mul_of_pos_left hYn_bound (by positivity)
        _ = ((2 : ℝ) / 3) * (p : ℝ) ^ e * M ^ (2 ^ (n - 1)) := by ring
    have hcoeff_le1 : ((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 3) ^ (2 ^ r) ≤ 1 := by
      have hr_le : r ≤ 2 ^ r := Nat.le_of_lt Nat.lt_two_pow_self
      have h13_le : ((13 : ℝ) / 12) ^ r ≤ ((13 : ℝ) / 12) ^ (2 ^ r) :=
        pow_le_pow_right₀ (by norm_num) hr_le
      calc ((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 3) ^ (2 ^ r)
          ≤ ((13 : ℝ) / 12) ^ (2 ^ r) * ((2 : ℝ) / 3) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_right h13_le (by positivity)
        _ = ((13 : ℝ) / 18) ^ (2 ^ r) := by rw [← mul_pow]; norm_num
        _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hst2_pe : (q : ℝ) ^ (f - 2 ^ r) < 3 * ((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K) := by
      have h1 := pow_lt_pow_left₀ h4A2_lt (by positivity) (pow_ne_zero r (by norm_num : (2 : ℕ) ≠ 0))
      have hrhs : (((2 : ℝ) / 3) * (p : ℝ) ^ e * M ^ (2 ^ (n - 1))) ^ (2 ^ r) =
          ((2 : ℝ) / 3) ^ (2 ^ r) * ((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K) := by
        rw [mul_pow, mul_pow, ← pow_mul M]
        have hexp : 2 ^ (n - 1) * 2 ^ r = 2 ^ K := by
          rw [← pow_add]; congr 1; omega
        rw [hexp]
      rw [hrhs] at h1
      have h2 : 3 * ((13 : ℝ) / 12) ^ r * (4 * (A2 : ℝ)) ^ (2 ^ r) <
          3 * (((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 3) ^ (2 ^ r)) *
            (((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K)) := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 3 * ((13 : ℝ) / 12) ^ r)
        linarith only [this]
      have h3 : 3 * (((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 3) ^ (2 ^ r)) *
          (((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K)) ≤
          3 * ((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K) := by
        have hnn : (0 : ℝ) ≤ ((p : ℝ) ^ e) ^ (2 ^ r) * M ^ (2 ^ K) := by positivity
        have h3c : 3 * (((13 : ℝ) / 12) ^ r * ((2 : ℝ) / 3) ^ (2 ^ r)) ≤ 3 * 1 :=
          mul_le_mul_of_nonneg_left hcoeff_le1 (by norm_num)
        have hmul := mul_le_mul_of_nonneg_right h3c hnn
        linarith only [hmul]
      linarith only [hst2, h2, h3]
    have h22r_le : 2 * 2 ^ r ≤ 2 ^ K := by
      have : r + 1 ≤ K := by omega
      calc 2 * 2 ^ r = 2 ^ (r + 1) := by rw [pow_succ']
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) this
    have hpe2_ge84 : (84 : ℝ) ≤ (p : ℝ) ^ e / 2 := by linarith only [hpe_ge169]
    have hlhs_pe : ((84 : ℝ) ^ 14) ^ (2 ^ K) * ((p : ℝ) ^ e) ^ (2 ^ r) <
        (q : ℝ) ^ (f - 2 ^ r) * (2 : ℝ) ^ (2 ^ r) := by
      have hq_gt : (p : ℝ) ^ e / 2 < (q : ℝ) := by linarith only [hpe_lt_2q]
      have hpow_q : ((p : ℝ) ^ e / 2) ^ (f - 2 ^ r) < (q : ℝ) ^ (f - 2 ^ r) :=
        pow_lt_pow_left₀ hq_gt (by positivity) (by omega)
      have hsplit_e : f - 2 ^ r = (f - 2 * 2 ^ r) + 2 ^ r := by omega
      have hsplit_pow : ((p : ℝ) ^ e / 2) ^ (f - 2 ^ r) * (2 : ℝ) ^ (2 ^ r) =
          ((p : ℝ) ^ e / 2) ^ (f - 2 * 2 ^ r) * ((p : ℝ) ^ e) ^ (2 ^ r) := by
        rw [hsplit_e, pow_add, mul_assoc, ← mul_pow, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      have h84_le : ((84 : ℝ) ^ 14) ^ (2 ^ K) ≤ ((p : ℝ) ^ e / 2) ^ (f - 2 * 2 ^ r) := by
        rw [← pow_mul]
        calc (84 : ℝ) ^ (14 * 2 ^ K)
            ≤ (84 : ℝ) ^ (f - 2 * 2 ^ r) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ ((p : ℝ) ^ e / 2) ^ (f - 2 * 2 ^ r) := pow_le_pow_left₀ (by norm_num) hpe2_ge84 _
      calc ((84 : ℝ) ^ 14) ^ (2 ^ K) * ((p : ℝ) ^ e) ^ (2 ^ r)
          ≤ ((p : ℝ) ^ e / 2) ^ (f - 2 * 2 ^ r) * ((p : ℝ) ^ e) ^ (2 ^ r) :=
            mul_le_mul_of_nonneg_right h84_le (by positivity)
        _ = ((p : ℝ) ^ e / 2) ^ (f - 2 ^ r) * (2 : ℝ) ^ (2 ^ r) := hsplit_pow.symm
        _ < (q : ℝ) ^ (f - 2 ^ r) * (2 : ℝ) ^ (2 ^ r) :=
            mul_lt_mul_of_pos_right hpow_q (by positivity)
    have hkill_lt : ((84 : ℝ) ^ 14) ^ (2 ^ K) < (6 * M) ^ (2 ^ K) := by
      have h1 : ((84 : ℝ) ^ 14) ^ (2 ^ K) * ((p : ℝ) ^ e) ^ (2 ^ r) <
          (3 * (2 : ℝ) ^ (2 ^ r) * M ^ (2 ^ K)) * ((p : ℝ) ^ e) ^ (2 ^ r) := by
        have := mul_lt_mul_of_pos_right hst2_pe (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 ^ r))
        linarith only [hlhs_pe, this]
      have h2 := lt_of_mul_lt_mul_right h1 (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ e) ^ (2 ^ r))
      have h3 : 3 * (2 : ℝ) ^ (2 ^ r) ≤ (6 : ℝ) ^ (2 ^ K) := by
        have h3_le : (3 : ℝ) ≤ (3 : ℝ) ^ (2 ^ K) := le_self_pow₀ (by norm_num) (by omega)
        have h2_le : (2 : ℝ) ^ (2 ^ r) ≤ (2 : ℝ) ^ (2 ^ K) :=
          pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr_le_K)
        calc 3 * (2 : ℝ) ^ (2 ^ r) ≤ (3 : ℝ) ^ (2 ^ K) * (2 : ℝ) ^ (2 ^ K) :=
              mul_le_mul h3_le h2_le (by positivity) (by positivity)
          _ = (6 : ℝ) ^ (2 ^ K) := by rw [← mul_pow]; norm_num
      have h4 : 3 * (2 : ℝ) ^ (2 ^ r) * M ^ (2 ^ K) ≤ (6 * M) ^ (2 ^ K) := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h3 (by positivity)
      linarith only [h2, h4]
    have hbase_kill : 6 * M < (84 : ℝ) ^ 14 := by dsimp only [M]; norm_num
    exact real_pow_contradiction (by positivity) (by positivity) (by omega) hbase_kill hkill_lt

/-- **Master Exponent Bound for `|F| = 2` Solutions at Infinity (`T = 100 / 91`)**:
For any distinct primes `p, q ≥ 5`, exponents `e, f ≥ 2`, and nonempty finite set `S` of primes
`≥ 5` disjoint from `{p, q}`, if `ratio p e * ratio q f * ∏_{s ∈ S} s / (s - 1) = 100 / 91`, then
`f < 16 * 2 ^ S.card - 1`. -/
theorem inf_F2_100_91_exp_bound {p q e f : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91) :
    f < 16 * 2 ^ S.card - 1 := by
  by_contra hf_not
  have hf_big : 16 * 2 ^ S.card - 1 ≤ f := by omega
  set K := S.card with hK_def
  have hK1 : 1 ≤ K := Finset.Nonempty.card_pos hS_ne
  have h2K_ge2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK1
  have hf31 : 31 ≤ f := by omega
  obtain ⟨hq13, hS13, hp11, hp_disj⟩ :=
    inf_F2_prime_lower_bounds hp hp5 he hq hq5 (by omega) hS heq
  -- Stage 1: build Sstar := insert p (insert q S), sort it, and find crossing index n
  set Sstar := insert p (insert q S) with hSstar_def
  have hp_not_qS : p ∉ insert q S := by
    intro h; rcases Finset.mem_insert.1 h with h1 | h2
    · exact hpq h1
    · exact hpS h2
  have hSstar_card : Sstar.card = K + 2 := by
    rw [hSstar_def, Finset.card_insert_of_notMem hp_not_qS, Finset.card_insert_of_notMem hqS, hK_def]
  have hSstar_prop : ∀ x ∈ Sstar, x.Prime ∧ 5 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact ⟨hp, hp5⟩
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · exact ⟨hq, hq5⟩
      · exact hS x hx2
  have hSstar_ge11 : ∀ x ∈ Sstar, 11 ≤ x := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx1
    · exact hp11
    · rcases Finset.mem_insert.1 hx1 with rfl | hx2
      · omega
      · have := hS13 x hx2; omega
  set L := Sstar.sort (· ≤ ·) with hL_def
  have hL_len : L.length = K + 2 := by rw [hL_def, Finset.length_sort, hSstar_card]
  have hnodup : L.Nodup := Finset.sort_nodup Sstar (· ≤ ·)
  let u : ℕ → ℕ := fun i => L[i]!
  have hu_mem : ∀ i < K + 2, u i ∈ Sstar := by
    intro i hi
    have hi' : i < L.length := by omega
    dsimp only [u]; rw [getElem!_pos L i hi']
    exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
  have hu_ge11 : ∀ i < K + 2, 11 ≤ u i := fun i hi => hSstar_ge11 _ (hu_mem i hi)
  have hu_ge2 : ∀ i < K + 2, 2 ≤ u i := fun i hi => by have := hu_ge11 i hi; omega
  have hu_mono : ∀ i j, i ≤ j → j < K + 2 → u i ≤ u j := by
    intro i j hij hj
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    dsimp only [u]; rw [getElem!_pos L i hi', getElem!_pos L j hj']
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 (Finset.pairwise_sort Sstar (· ≤ ·)) i j hi' hj' hlt
  have hu_inj : ∀ i < K + 2, ∀ j < K + 2, u i = u j → i = j := by
    intro i hi j hj hij
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    dsimp only [u] at hij; rw [getElem!_pos L i hi', getElem!_pos L j hj'] at hij
    exact (List.Nodup.getElem_inj_iff hnodup).1 hij
  have hprod_pref : ∀ j ≤ K + 2,
      ∏ i ∈ Finset.range j, ((u i : ℚ) / ((u i : ℚ) - 1)) =
        ((∏ i ∈ Finset.range j, u i : ℕ) : ℚ) /
          ((∏ i ∈ Finset.range j, (u i - 1) : ℕ) : ℚ) := by
    intro j hj
    rw [Finset.prod_div_distrib]
    congr 1
    · simp
    · rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have h2 := hu_ge2 i (by have := Finset.mem_range.1 hi; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ u i), Nat.cast_one]
  -- Full Euler product over Sstar exceeds 100 / 91
  have hfull_gt : (100 : ℚ) / 91 < ∏ i ∈ Finset.range (K + 2), ((u i : ℚ) / ((u i : ℚ) - 1)) := by
    have h1 : ∏ i ∈ Finset.range (K + 2), ((u i : ℚ) / ((u i : ℚ) - 1)) =
        ∏ x ∈ Sstar, ((x : ℚ) / ((x : ℚ) - 1)) := by
      rw [← hSstar_card]; exact (sort_prod_all_eq (U := Sstar) (fun x => (x : ℚ) / ((x : ℚ) - 1))).symm
    rw [h1, hSstar_def, Finset.prod_insert hp_not_qS, Finset.prod_insert hqS, ← heq, mul_assoc]
    have hp_lt : ratio p e < (p : ℚ) / ((p : ℚ) - 1) := ratio_lt_limit hp e
    have hq_lt : ratio q f < (q : ℚ) / ((q : ℚ) - 1) := ratio_lt_limit hq f
    have hrat_p_pos : 0 < ratio p e := by linarith [one_lt_ratio hp he]
    have hrat_q_pos : 0 < ratio q f := by linarith [one_lt_ratio hq hf]
    have hS_pos : 0 < ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) :=
      euler_prod_pos S fun s hs => by have := (hS s hs).2; omega
    have hpq_lt : ratio p e * ratio q f < ((p : ℚ) / ((p : ℚ) - 1)) * ((q : ℚ) / ((q : ℚ) - 1)) :=
      mul_lt_mul'' hp_lt hq_lt hrat_p_pos.le hrat_q_pos.le
    have := mul_lt_mul_of_pos_right hpq_lt hS_pos
    linarith only [this]
  have hfull_nat : 100 * ∏ i ∈ Finset.range (K + 2), (u i - 1) <
      91 * ∏ i ∈ Finset.range (K + 2), u i := by
    rw [hprod_pref (K + 2) le_rfl] at hfull_gt
    have hYq : (0 : ℚ) < ((∏ i ∈ Finset.range (K + 2), (u i - 1) : ℕ) : ℚ) := by
      exact_mod_cast Finset.prod_pos fun i hi => by have := hu_ge2 i (Finset.mem_range.1 hi); omega
    rw [div_lt_div_iff₀ (by norm_num) hYq] at hfull_gt
    have hcast : ((100 * ∏ i ∈ Finset.range (K + 2), (u i - 1) : ℕ) : ℚ) <
        ((91 * ∏ i ∈ Finset.range (K + 2), u i : ℕ) : ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast hcast
  have hnondeg : ∀ j ≤ K + 2,
      100 * ∏ i ∈ Finset.range j, (u i - 1) ≠ 91 * ∏ i ∈ Finset.range j, u i := by
    intro j hj heqj
    have hjl : j ≤ (Sstar.sort (· ≤ ·)).length := by rw [← hL_def]; omega
    have hsub : (Finset.range j).image u ⊆ Sstar := sort_prefix_subset hjl
    apply no_euler_prod_eq_100_91 (fun x hx => hSstar_prop x (hsub hx))
    rw [sort_prod_prefix_eq hjl (fun x => (x : ℚ) / ((x : ℚ) - 1)), hprod_pref j hj]
    have hYq : ((∏ i ∈ Finset.range j, (u i - 1) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < ∏ i ∈ Finset.range j, (u i - 1) :=
        Finset.prod_pos fun i hi => by have := hu_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
      positivity
    rw [div_eq_div_iff hYq (by norm_num)]
    have hcast : ((91 * ∏ i ∈ Finset.range j, u i : ℕ) : ℚ) =
        ((100 * ∏ i ∈ Finset.range j, (u i - 1) : ℕ) : ℚ) := by exact_mod_cast heqj.symm
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
  obtain ⟨n, hn1, hn_le, hpref, hcross⟩ := exists_crossing_index (by norm_num) hfull_nat hnondeg
  -- Stage 1 prefix bound from euler_prefix_bound + log(100/91) ≥ 9/100
  set M : ℝ := (80000 : ℝ) / 9
  have hM_ge1 : (1 : ℝ) ≤ M := by dsimp only [M]; norm_num
  set Yn : ℕ := ∏ i ∈ Finset.range n, (u i - 1)
  set Xn : ℕ := ∏ i ∈ Finset.range n, u i
  have hYn_pos : 0 < Yn :=
    Finset.prod_pos fun i hi => by have := hu_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
  have hYn_bound : (Yn : ℝ) < (1 / 100 : ℝ) * M ^ (2 ^ (n - 1)) := by
    have hU := euler_prefix_bound (v := u) (m := n) (A := 100) (B := 91)
      hn1 (by norm_num) (by norm_num) (fun i hi => hu_ge2 i (by omega))
      (fun i j hij hj => hu_mono i j hij (by omega)) hpref hcross
    have hlog := real_log_100_91_ge
    have hbase : 8 * (100 : ℝ) / Real.log ((100 : ℝ) / 91) ≤ M := by
      dsimp only [M]
      rw [div_le_iff₀ (by linarith only [hlog])]
      linarith only [hlog]
    have hpow : (8 * (100 : ℝ) / Real.log ((100 : ℝ) / 91)) ^ (2 ^ (n - 1)) ≤ M ^ (2 ^ (n - 1)) :=
      pow_le_pow_left₀ (div_nonneg (by norm_num) (by linarith only [hlog])) hbase _
    have hmul := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have hU' : (Yn : ℝ) < (1 / (100 : ℝ)) * (8 * (100 : ℝ) / Real.log ((100 : ℝ) / 91)) ^ (2 ^ (n - 1)) := by
      simpa [Yn] using hU
    linarith only [hU', hmul]
  -- Define prefix finset Pref := (range n).image u
  set Pref := (Finset.range n).image u
  have hnl : n ≤ (Sstar.sort (· ≤ ·)).length := by rw [← hL_def]; omega
  have hPref_sub : Pref ⊆ Sstar := sort_prefix_subset hnl
  have hPref_card : Pref.card = n := by
    rw [Finset.card_image_of_injOn (fun a ha b hb hab =>
          hu_inj a (by have := Finset.mem_range.1 ha; omega)
            b (by have := Finset.mem_range.1 hb; omega) hab),
        Finset.card_range]
  have hYn_eq_Pref : Yn = ∏ x ∈ Pref, (x - 1) := by
    symm
    rw [Finset.prod_image (fun a ha b hb hab =>
      hu_inj a (by have := Finset.mem_range.1 ha; omega)
        b (by have := Finset.mem_range.1 hb; omega) hab)]
  have hPn_eq : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) = (Xn : ℚ) / (Yn : ℚ) := by
    rw [sort_prod_prefix_eq hnl (fun x => (x : ℚ) / ((x : ℚ) - 1)), hprod_pref n hn_le]
  have hPn_gt : (100 : ℚ) / 91 < ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) := by
    rw [hPn_eq]
    have hYq : (0 : ℚ) < (Yn : ℚ) := by exact_mod_cast hYn_pos
    rw [div_lt_div_iff₀ (by norm_num) hYq]
    have hcast : ((100 * Yn : ℕ) : ℚ) < ((91 * Xn : ℕ) : ℚ) := by exact_mod_cast hcross
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
  have hPn_gap_lower : (1 : ℚ) / (91 * (Yn : ℚ)) ≤
      ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) - (100 : ℚ) / 91 := by
    rw [hPn_eq]
    have hYq : (0 : ℚ) < (Yn : ℚ) := by exact_mod_cast hYn_pos
    have hid : (Xn : ℚ) / (Yn : ℚ) - (100 : ℚ) / 91 =
        (91 * (Xn : ℚ) - 100 * (Yn : ℚ)) / (91 * (Yn : ℚ)) := by field_simp
    rw [hid]
    have hnum : (1 : ℚ) ≤ 91 * (Xn : ℚ) - 100 * (Yn : ℚ) := by
      have : 100 * Yn + 1 ≤ 91 * Xn := hcross
      have hcast : (100 : ℚ) * (Yn : ℚ) + 1 ≤ 91 * (Xn : ℚ) := by exact_mod_cast this
      linarith
    exact div_le_div_of_nonneg_right hnum (by positivity)
  -- Case split on p ∈ Pref and q ∈ Pref
  by_cases hpP : p ∈ Pref
  · by_cases hqP : q ∈ Pref
    · -- CASE 3: both p ∈ Pref and q ∈ Pref
      have hn2 : 2 ≤ n := by
        have h2 : ({p, q} : Finset ℕ) ⊆ Pref := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx1
          · exact hpP
          · rw [Finset.mem_singleton.1 hx1]; exact hqP
        have hcard2 : ({p, q} : Finset ℕ).card = 2 := Finset.card_pair hpq
        have := Finset.card_le_card h2
        omega
      have hun1_ge13 : 13 ≤ u (n - 1) := by
        have h11 : 11 ≤ u 0 := hu_ge11 0 (by omega)
        have hlt : u 0 < u (n - 1) := by
          have hle := hu_mono 0 (n - 1) (by omega) (by omega)
          have hne : u 0 ≠ u (n - 1) := fun h => by
            have := hu_inj 0 (by omega) (n - 1) (by omega) h; omega
          omega
        have hprime := (hSstar_prop _ (hu_mem (n - 1) (by omega))).1
        by_contra hlt13
        have : u (n - 1) = 12 := by omega
        rw [this] at hprime; norm_num at hprime
      have hPn_upper : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) < ((100 : ℚ) / 91) * ((13 : ℚ) / 12) := by
        rw [sort_prod_prefix_eq hnl (fun x => (x : ℚ) / ((x : ℚ) - 1))]
        have hsplit : ∏ i ∈ Finset.range n, ((u i : ℚ) / ((u i : ℚ) - 1)) =
            (∏ i ∈ Finset.range (n - 1), ((u i : ℚ) / ((u i : ℚ) - 1))) *
              ((u (n - 1) : ℚ) / ((u (n - 1) : ℚ) - 1)) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ n), Finset.prod_range_succ]
        rw [hsplit]
        have hprev_lt : ∏ i ∈ Finset.range (n - 1), ((u i : ℚ) / ((u i : ℚ) - 1)) < (100 : ℚ) / 91 := by
          rw [hprod_pref (n - 1) (by omega)]
          have hY1 : (0 : ℚ) < ((∏ i ∈ Finset.range (n - 1), (u i - 1) : ℕ) : ℚ) := by
            exact_mod_cast Finset.prod_pos fun i hi => by
              have := hu_ge2 i (by have := Finset.mem_range.1 hi; omega); omega
          rw [div_lt_div_iff₀ hY1 (by norm_num)]
          have hlt := hpref (n - 1) (by omega)
          have hcast : ((91 * ∏ i ∈ Finset.range (n - 1), u i : ℕ) : ℚ) <
              ((100 * ∏ i ∈ Finset.range (n - 1), (u i - 1) : ℕ) : ℚ) := by exact_mod_cast hlt
          simp only [Nat.cast_mul, Nat.cast_ofNat] at hcast; linarith
        have hlast_le : ((u (n - 1) : ℚ) / ((u (n - 1) : ℚ) - 1)) ≤ (13 : ℚ) / 12 := by
          have h13q : (13 : ℚ) ≤ u (n - 1) := by exact_mod_cast hun1_ge13
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have hlast_pos : (0 : ℚ) < (u (n - 1) : ℚ) / ((u (n - 1) : ℚ) - 1) := by
          have h13q : (13 : ℚ) ≤ u (n - 1) := by exact_mod_cast hun1_ge13
          exact div_pos (by linarith) (by linarith)
        calc (∏ i ∈ Finset.range (n - 1), ((u i : ℚ) / ((u i : ℚ) - 1))) *
              ((u (n - 1) : ℚ) / ((u (n - 1) : ℚ) - 1))
            < ((100 : ℚ) / 91) * ((u (n - 1) : ℚ) / ((u (n - 1) : ℚ) - 1)) :=
              mul_lt_mul_of_pos_right hprev_lt hlast_pos
          _ ≤ ((100 : ℚ) / 91) * ((13 : ℚ) / 12) :=
              mul_le_mul_of_nonneg_left hlast_le (by norm_num)
      exact inf_F2_case3 hp hp5 he hq hq5 hf hpq hS hpS hqS heq hf_big h2K_ge2 hq13 hS13 hp11
        hn_le hYn_pos hYn_bound hPref_sub hPref_card hYn_eq_Pref hPn_gap_lower hPn_upper hpP hqP
    · -- CASE 2a: p ∈ Pref and q ∉ Pref
      have hnot11 : 2 ≤ n → p ≠ 11 := by
        intro hn2 hp11_eq
        have hu0_eq : u 0 = 11 := by
          have h11_mem : 11 ∈ L := (Finset.mem_sort (· ≤ ·)).2 (hp11_eq ▸ Finset.mem_insert_self p _)
          obtain ⟨i0, hi0, hLi0⟩ := List.mem_iff_getElem.1 h11_mem
          have hui0 : u i0 = 11 := by dsimp only [u]; rw [getElem!_pos L i0 hi0, hLi0]
          have hle := hu_mono 0 i0 (Nat.zero_le i0) (by omega)
          have hge := hu_ge11 0 (by omega)
          omega
        have h1 := hpref 1 (by omega)
        simp only [Finset.range_one, Finset.prod_singleton, hu0_eq] at h1
        omega
      exact inf_F2_case2a hp hp5 he hq hq5 hf hpq hS hpS hqS heq hf_big h2K_ge2 hf31
        hq13 hS13 hp11 hp_disj hn1 hYn_bound hPref_sub hPref_card hYn_eq_Pref hPn_gt hpP hqP hnot11
  · by_cases hqP : q ∈ Pref
    · -- CASE 2b: p ∉ Pref and q ∈ Pref
      set S1 := Pref.erase q
      have hS1_sub : S1 ⊆ S := by
        intro x hx
        have hxq : x ≠ q := (Finset.mem_erase.1 hx).1
        have hxP : x ∈ Pref := (Finset.mem_erase.1 hx).2
        rcases Finset.mem_insert.1 (hPref_sub hxP) with rfl | hx1
        · exact absurd hxP hpP
        · rcases Finset.mem_insert.1 hx1 with rfl | hx2
          · exact absurd rfl hxq
          · exact hx2
      have hS1_card : S1.card = n - 1 := by rw [Finset.card_erase_of_mem hqP, hPref_card]
      have hn_le_K1 : n ≤ K + 1 := by have := Finset.card_le_card hS1_sub; omega
      have hPn_split : ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) =
          ((q : ℚ) / ((q : ℚ) - 1)) * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
        rw [← Finset.mul_prod_erase Pref _ hqP]
      have h100_ge : ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) ≤ (100 : ℚ) / 91 := by
        rw [← heq]
        have hrat_p_gt1 : 1 < ratio p e := one_lt_ratio hp he
        have hrat_q_pos : 0 < ratio q f := by linarith [one_lt_ratio hq hf]
        have hmono := euler_prod_mono_subset hS1_sub fun s hs => by have := (hS s hs).2; omega
        have hS1_pos := euler_prod_pos S1 fun s hs => by have := (hS s (hS1_sub hs)).2; omega
        have h1 : ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) ≤
            ratio p e * ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
          have : ratio q f ≤ ratio p e * ratio q f := le_mul_of_one_le_left hrat_q_pos.le hrat_p_gt1.le
          exact mul_le_mul_of_nonneg_right this hS1_pos.le
        have h2 : ratio p e * ratio q f * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) ≤
            ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_left hmono (mul_pos (by linarith) hrat_q_pos).le
        exact h1.trans h2
      have hPS1_lt : ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) < (100 : ℚ) / 91 := by
        have hrat_q_gt1 : 1 < ratio q f := one_lt_ratio hq hf
        have hS1_pos := euler_prod_pos S1 fun s hs => by have := (hS s (hS1_sub hs)).2; omega
        nlinarith
      have hrat_gap : (q : ℚ) / ((q : ℚ) - 1) - ratio q f < ((7 : ℚ) / 6) / (q : ℚ) ^ f := by
        rw [ratio_gap_eq hq]
        have hq13_q : (13 : ℚ) ≤ q := by exact_mod_cast hq13
        have hqf_pos : (0 : ℚ) < (q : ℚ) ^ f := by positivity
        rw [div_lt_div_iff₀ (mul_pos (by linarith only [hq13_q]) (by positivity)) hqf_pos]
        nlinarith only [hq13_q, hqf_pos]
      have hqf_lt_Yn : (q : ℝ) ^ f < (700 / 6 : ℝ) * (Yn : ℝ) := by
        have hdiff_pos : (0 : ℚ) < (q : ℚ) / ((q : ℚ) - 1) - ratio q f :=
          sub_pos.2 (ratio_lt_limit hq f)
        have hcomb : (1 : ℚ) / (91 * (Yn : ℚ)) < (((7 : ℚ) / 6) / (q : ℚ) ^ f) * ((100 : ℚ) / 91) := by
          calc (1 : ℚ) / (91 * (Yn : ℚ))
              ≤ ∏ x ∈ Pref, ((x : ℚ) / ((x : ℚ) - 1)) - (100 : ℚ) / 91 := hPn_gap_lower
            _ ≤ ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ∏ s ∈ S1, ((s : ℚ) / ((s : ℚ) - 1)) := by
                rw [hPn_split]; linarith only [h100_ge]
            _ < ((q : ℚ) / ((q : ℚ) - 1) - ratio q f) * ((100 : ℚ) / 91) :=
                mul_lt_mul_of_pos_left hPS1_lt hdiff_pos
            _ < (((7 : ℚ) / 6) / (q : ℚ) ^ f) * ((100 : ℚ) / 91) :=
                mul_lt_mul_of_pos_right hrat_gap (by norm_num)
        have hsimp : (((7 : ℚ) / 6) / (q : ℚ) ^ f) * ((100 : ℚ) / 91) =
            (700 / 6 : ℚ) / (91 * (q : ℚ) ^ f) := by field_simp; ring
        rw [hsimp, div_lt_div_iff₀ (by positivity) (by positivity)] at hcomb
        have hqf_q : (q : ℚ) ^ f < (700 / 6 : ℚ) * (Yn : ℚ) := by linarith only [hcomb]
        have hqf_r : (((q : ℚ) ^ f : ℚ) : ℝ) < (((700 / 6 : ℚ) * (Yn : ℚ)) : ℝ) := by
          exact_mod_cast hqf_q
        simpa using hqf_r
      have hqf_M : (q : ℝ) ^ f < (7 / 6 : ℝ) * M ^ (2 ^ K) := by
        have hpow : M ^ (2 ^ (n - 1)) ≤ M ^ (2 ^ K) :=
          pow_le_pow_right₀ hM_ge1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hYn_le : (Yn : ℝ) < (1 / 100 : ℝ) * M ^ (2 ^ K) := by
          have := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 1 / 100)
          linarith only [hYn_bound, this]
        have hmul := mul_lt_mul_of_pos_left hYn_le (by norm_num : (0 : ℝ) < 700 / 6)
        linarith only [hqf_lt_Yn, hmul]
      have h13_lhs : ((13 : ℝ) ^ 16) ^ (2 ^ K) ≤ 13 * (q : ℝ) ^ f := by
        rw [← pow_mul]
        have h1 : (13 : ℝ) ^ (16 * 2 ^ K) = 13 * (13 : ℝ) ^ (16 * 2 ^ K - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 16 * 2 ^ K), pow_succ']
        rw [h1]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        calc (13 : ℝ) ^ (16 * 2 ^ K - 1)
            ≤ (13 : ℝ) ^ f := pow_le_pow_right₀ (by norm_num) hf_big
          _ ≤ (q : ℝ) ^ f := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq13) _
      have h13_rhs : 13 * ((7 / 6 : ℝ) * M ^ (2 ^ K)) < (4 * M) ^ (2 ^ K) := by
        rw [mul_pow]
        have h4_ge : (16 : ℝ) ≤ (4 : ℝ) ^ (2 ^ K) := by
          calc (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
            _ ≤ (4 : ℝ) ^ (2 ^ K) := pow_le_pow_right₀ (by norm_num) h2K_ge2
        have hM_pos : (0 : ℝ) < M ^ (2 ^ K) := by positivity
        nlinarith only [h4_ge, hM_pos]
      have hbase_kill : 4 * M < (13 : ℝ) ^ 16 := by dsimp only [M]; norm_num
      exact real_pow_contradiction (by positivity) (by positivity) (by omega) hbase_kill
        (lt_of_le_of_lt h13_lhs (lt_trans (mul_lt_mul_of_pos_left hqf_M (by norm_num)) h13_rhs))
    · -- CASE 1: p ∉ Pref and q ∉ Pref ⇒ Pref ⊆ S ⇒ ∏_{s ∈ S} ≥ P_n > 100/91, impossible!
      have hPref_S : Pref ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.1 (hPref_sub hx) with rfl | hx1
        · exact absurd hx hpP
        · rcases Finset.mem_insert.1 hx1 with rfl | hx2
          · exact absurd hx hqP
          · exact hx2
      have hle_S := euler_prod_mono_subset hPref_S fun s hs => by have := (hS s hs).2; omega
      have hrat_p_gt1 : 1 < ratio p e := one_lt_ratio hp he
      have hrat_q_gt1 : 1 < ratio q f := one_lt_ratio hq hf
      have hS_pos := euler_prod_pos S fun s hs => by have := (hS s hs).2; omega
      have hlt_S : ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) < (100 : ℚ) / 91 := by
        rw [← heq]
        have hpq_gt1 : 1 < ratio p e * ratio q f := by nlinarith
        exact lt_mul_of_one_lt_left hS_pos hpq_gt1
      linarith only [hPn_gt, hle_S, hlt_S]

/-- Symmetric Master Exponent Bound on the first exponent `e`. -/
theorem inf_F2_100_91_exp_bound_left {p q e f : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91) :
    e < 16 * 2 ^ S.card - 1 :=
  inf_F2_100_91_exp_bound hq hq5 hf hp hp5 he hpq.symm hS_ne hS hqS hpS
    (by rw [mul_comm (ratio q f)]; exact heq)

/-- **Uniform-in-`K` 2-Adic Excess Impossibility (`T = 100 / 91`)**:
No `|F| = 2` solution at infinity for `T = 100 / 91` exists whenever `2 ^ (S.card + 4) ∣ (f + 1)`.
Equivalently, every 2-adic class with `|S| ≤ max(α, β) - 3` has zero solutions, uniformly for
all `K = 1, 2, 3, …`. -/
theorem no_inf_F2_100_91_of_two_adic_dvd {p q e f : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91)
    (hdvd : 2 ^ (S.card + 4) ∣ f + 1) : False := by
  have hbound := inf_F2_100_91_exp_bound hp hp5 he hq hq5 hf hpq hS_ne hS hpS hqS heq
  have hle : 2 ^ (S.card + 4) ≤ f + 1 := Nat.le_of_dvd (by omega) hdvd
  have hpow : 2 ^ (S.card + 4) = 16 * 2 ^ S.card := by
    rw [pow_add]; norm_num; ring
  omega

private lemma odd_finset_prod' (U : Finset ℕ) (hU : ∀ u ∈ U, Odd u) : Odd (∏ u ∈ U, u) := by
  induction U using Finset.induction_on with
  | empty => exact odd_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hU a (Finset.mem_insert_self a t)).mul (ih fun u hu => hU u (Finset.mem_insert_of_mem hu))

/-- **Uniform-in-`K` Even–Odd Impossibility (`T = 100 / 91`)**:
There is NO `|F| = 2` solution at infinity to
`ratio p e * ratio q f * ∏_{s ∈ S} s / (s - 1) = 100 / 91`
with `Even e` and `Odd f` (for any distinct primes `p, q ≥ 5`, `e, f ≥ 2`, and any nonempty
finite set `S` of primes `≥ 5` disjoint from `{p, q}`).
This simultaneously eliminates all infinitely many even–odd 2-adic classes `(-1, K + 3)` for
every `K = 1, 2, 3, …` with zero computer search. -/
theorem no_inf_F2_100_91_even_odd {p q e f : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he : 2 ≤ e)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hf : 2 ≤ f) (hpq : p ≠ q)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ 5 ≤ s) (hpS : p ∉ S) (hqS : q ∉ S)
    (heq : ratio p e * ratio q f * ∏ s ∈ S, ((s : ℚ) / ((s : ℚ) - 1)) = (100 : ℚ) / 91)
    (he_even : Even e) (hf_odd : Odd f) : False := by
  -- Clear denominators to obtain the exact Nat equation
  have hS_ge2 : ∀ s ∈ S, 2 ≤ s := fun s hs => by have := (hS s hs).2; omega
  have hK_pos : 0 < ∏ s ∈ S, s := Finset.prod_pos fun s hs => (hS s hs).1.pos
  have hPhi_pos : 0 < ∏ s ∈ S, (s - 1) :=
    Finset.prod_pos fun s hs => by have := hS_ge2 s hs; omega
  have hσp_pos : 0 < σ 1 (p ^ e) := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (p ^ e).divisors := Nat.one_mem_divisors.2 (pow_ne_zero e hp.ne_zero)
    have hle : 1 ^ 1 ≤ ∑ d ∈ (p ^ e).divisors, d ^ 1 :=
      Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    omega
  have hσq_pos : 0 < σ 1 (q ^ f) := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (q ^ f).divisors := Nat.one_mem_divisors.2 (pow_ne_zero f hq.ne_zero)
    have hle : 1 ^ 1 ≤ ∑ d ∈ (q ^ f).divisors, d ^ 1 :=
      Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    omega
  have hnat : 91 * σ 1 (p ^ e) * σ 1 (q ^ f) * ∏ s ∈ S, s =
      100 * (1 + p ^ e) * (1 + q ^ f) * ∏ s ∈ S, (s - 1) := by
    have hdiv := euler_prod_eq_div S hS_ge2
    rw [hdiv] at heq
    unfold ratio at heq
    have h1p : (1 : ℚ) + (p : ℚ) ^ e ≠ 0 := by positivity
    have h1q : (1 : ℚ) + (q : ℚ) ^ f ≠ 0 := by positivity
    have hPhi_q : ((∏ s ∈ S, (s - 1) : ℕ) : ℚ) ≠ 0 := by positivity
    rw [div_mul_div_comm, div_mul_div_comm,
        div_eq_div_iff (mul_ne_zero (mul_ne_zero h1p h1q) hPhi_q) (by norm_num)] at heq
    have hcast : ((91 * σ 1 (p ^ e) * σ 1 (q ^ f) * ∏ s ∈ S, s : ℕ) : ℚ) =
        ((100 * (1 + p ^ e) * (1 + q ^ f) * ∏ s ∈ S, (s - 1) : ℕ) : ℚ) := by
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact_mod_cast hcast
  -- Take 2-adic valuation of both sides
  have hK_odd : (∏ s ∈ S, s) % 2 = 1 :=
    Nat.odd_iff.1 (odd_finset_prod' S fun s hs => (hS s hs).1.odd_of_ne_two (by have := (hS s hs).2; omega))
  have hv2_lhs : padicValNat 2 (91 * σ 1 (p ^ e) * σ 1 (q ^ f) * ∏ s ∈ S, s) =
      padicValNat 2 (σ 1 (p ^ e)) + padicValNat 2 (σ 1 (q ^ f)) := by
    rw [padicValNat.mul (Nat.mul_pos (Nat.mul_pos (by norm_num) hσp_pos) hσq_pos).ne' hK_pos.ne',
        padicValNat.mul (Nat.mul_pos (by norm_num) hσp_pos).ne' hσq_pos.ne',
        padicValNat.mul (by norm_num) hσp_pos.ne',
        padicValNat_two_of_mod_two (by norm_num : 91 % 2 = 1),
        padicValNat_two_of_mod_two hK_odd, zero_add, add_zero]
  have hv2_100 : padicValNat 2 100 = 2 := by
    have : 100 = 2 ^ 2 * 25 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat_two_of_mod_two (by norm_num), add_zero]
  have h1p_ne : 1 + p ^ e ≠ 0 := by omega
  have h1q_ne : 1 + q ^ f ≠ 0 := by omega
  have hv2_rhs : padicValNat 2 (100 * (1 + p ^ e) * (1 + q ^ f) * ∏ s ∈ S, (s - 1)) =
      2 + padicValNat 2 (1 + p ^ e) + padicValNat 2 (1 + q ^ f) +
        ∑ s ∈ S, padicValNat 2 (s - 1) := by
    rw [padicValNat.mul (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero h1p_ne))
          (Nat.pos_of_ne_zero h1q_ne)).ne' hPhi_pos.ne',
        padicValNat.mul (Nat.mul_pos (by norm_num) (Nat.pos_of_ne_zero h1p_ne)).ne' h1q_ne,
        padicValNat.mul (by norm_num) h1p_ne, hv2_100,
        padicValNat_finset_prod' S (fun s => s - 1) (fun s hs => by have := hS_ge2 s hs; omega)]
  have hsum_ge : S.card ≤ ∑ s ∈ S, padicValNat 2 (s - 1) := by
    calc S.card = ∑ _s ∈ S, 1 := by simp
      _ ≤ ∑ s ∈ S, padicValNat 2 (s - 1) := by
        apply Finset.sum_le_sum
        intro s hs
        have hodd : Odd s := (hS s hs).1.odd_of_ne_two (by have := (hS s hs).2; omega)
        obtain ⟨k, hk⟩ := hodd
        exact one_le_padicValNat_of_dvd (by have := hS_ge2 s hs; omega) ⟨k, by omega⟩
  have hv2_eq : padicValNat 2 (σ 1 (p ^ e)) + padicValNat 2 (σ 1 (q ^ f)) =
      2 + padicValNat 2 (1 + p ^ e) + padicValNat 2 (1 + q ^ f) +
        ∑ s ∈ S, padicValNat 2 (s - 1) := by
    rw [← hv2_lhs, hnat, hv2_rhs]
  have hsub_p := padicValNat_sigma_sub_one_add_pow hp (by omega : 0 < e)
  have hsub_q := padicValNat_sigma_sub_one_add_pow hq (by omega : 0 < f)
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hf_not_even : ¬ Even f := Nat.not_even_iff_odd.2 hf_odd
  simp only [hp2, he_even, ↓reduceIte] at hsub_p
  simp only [hq2, hf_not_even, ↓reduceIte] at hsub_q
  have hv2_f1 : S.card + 4 ≤ padicValNat 2 (f + 1) := by omega
  have hdvd : 2 ^ (S.card + 4) ∣ f + 1 :=
    dvd_trans (Nat.pow_dvd_pow 2 hv2_f1) pow_padicValNat_dvd
  exact no_inf_F2_100_91_of_two_adic_dvd hp hp5 he hq hq5 hf hpq hS_ne hS hpS hqS heq hdvd

end OeisA63880
