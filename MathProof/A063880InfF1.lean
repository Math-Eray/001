import MathProof.A063880Bounds
import MathProof.A063880Structure
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

/-!
# A063880: Complete impossibility of `|F| = 1` solutions at infinity

Purely rational (`ℚ`) formalization (no `Real.log` needed!) of:
* `prod_lemma_sharp` : Sharp Tail-Product Bound eliminating the extra `n`-factor from
  Nielsen's `prod_lemma` via harmonic splitting `∑_{i=0}^{n-1} 1/((i+1)(i+2)) < 1`.
* `inf_F1_master` : Master reduction for `r(p, e) * ∏_{s ∈ S} s/(s - 1) = u / v`.
* `no_inf_F1_target2` : No `|F| = 1` solution for `T = 2` (all odd primes `p ≥ 3`).
* `no_inf_F1_target3` : No `|F| = 1` solution for `T = 3` (all odd primes `p ≥ 3`).
* `no_inf_F1_target_100_91` : No `|F| = 1` solution for `T = 100 / 91` (all odd primes `p ≥ 5`).
* `no_inf_F1_target_even` : No `|F| = 1` solution for `T = (N + 3) / N` (all odd `N ≥ 7`,
  all odd primes `p ≥ 3`).
-/

namespace OeisA63880

open scoped ArithmeticFunction.sigma BigOperators

section PureRationalTools

/-- Elementary Bernoulli product inequality in `ℚ`:
if `0 ≤ x i ≤ 1` for all `i ∈ s`, then `1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i)`. -/
theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx0 : ∀ i ∈ s, 0 ≤ x i) (hx1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.prod_insert hat]
    have ha0 : 0 ≤ x a := hx0 a (Finset.mem_insert_self a t)
    have ha1 : x a ≤ 1 := hx1 a (Finset.mem_insert_self a t)
    have ht0 : ∀ i ∈ t, 0 ≤ x i := fun i hi => hx0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, x i ≤ 1 := fun i hi => hx1 i (Finset.mem_insert_of_mem hi)
    have hprod_nonneg : 0 ≤ ∏ i ∈ t, (1 - x i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.2 (ht1 i hi)
    have hih := ih ht0 ht1
    have hsum_nonneg : 0 ≤ ∑ i ∈ t, x i := Finset.sum_nonneg ht0
    nlinarith

/-- Telescoping harmonic sum `∑_{i=0}^{n-1} 1 / ((i+1)(i+2)) = n / (n+1)`. -/
theorem sum_harmonic_pairs (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℚ) / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) =
      (n : ℚ) / ((n + 1 : ℕ) : ℚ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp
    ring

theorem sum_harmonic_pairs_lt_one (n : ℕ) :
    ∑ i ∈ Finset.range n, (1 : ℚ) / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) < 1 := by
  rw [sum_harmonic_pairs, div_lt_one (by positivity)]
  push_cast
  linarith

/-- Harmonic pigeonhole: if `c < ∑_{i < n} f i` with `0 < c`, then there is `i < n`
with `c / ((i+1)(i+2)) < f i`. -/
theorem exists_harmonic_gt {n : ℕ} {f : ℕ → ℚ} {c : ℚ} (hc : 0 < c)
    (hsum : c < ∑ i ∈ Finset.range n, f i) :
    ∃ i < n, c / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) < f i := by
  by_contra h
  push Not at h
  have hle : ∑ i ∈ Finset.range n, f i ≤
      ∑ i ∈ Finset.range n, c / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) := by
    apply Finset.sum_le_sum
    intro i hi
    exact h i (Finset.mem_range.1 hi)
  have hfac : ∑ i ∈ Finset.range n, c / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) =
      c * ∑ i ∈ Finset.range n, (1 : ℚ) / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hlt : c * ∑ i ∈ Finset.range n, (1 : ℚ) / (((i + 1 : ℕ) : ℚ) * ((i + 2 : ℕ) : ℚ)) < c := by
    simpa using mul_lt_mul_of_pos_left (sum_harmonic_pairs_lt_one n) hc
  linarith

private lemma nat_le_two_pow_pred (n : ℕ) (hn : 2 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 1 = (m - 1) + 1 := by omega
    rw [hsub, pow_succ]
    omega

private lemma two_mul_le_two_pow (k : ℕ) (hk : 1 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

private lemma four_mul_le_two_pow (m : ℕ) (hm : 4 ≤ m) : 4 * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

private lemma quad_le_twenty_pow_caseA (m : ℕ) (hm : 4 ≤ m) :
    (m + 1) * (m + 2) ≤ 20 ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub, pow_succ]
    nlinarith

private lemma exp_le_two_pow_sub_one_caseA (m : ℕ) (hm : 4 ≤ m) :
    (m + 1) * (m - 1) ≤ 2 ^ m - 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h4 : 4 * k ≤ 2 ^ k := four_mul_le_two_pow k hk
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub, pow_succ]
    obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hmul : (r + 1 + 1 + 1) * (r + 1) = (r + 1 + 1) * r + 2 * (r + 1) + 1 := by ring
    omega

private lemma caseA_nat_ineq {A B0 n : ℕ}
    (hAB : (A = 4 ∧ B0 = 8) ∨ (A = 5 ∧ B0 = 4)) (hn : 2 ≤ n) :
    (n * (n + 1)) ^ n ≤ A ^ (2 ^ (n - 1)) * B0 ^ (2 ^ (n - 1) - 1) := by
  have hbase : 20 ≤ A * B0 ∧ 4 ≤ A := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hpow : A ^ (2 ^ (n - 1)) * B0 ^ (2 ^ (n - 1) - 1) = (A * B0) ^ (2 ^ (n - 1) - 1) * A := by
    have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    rw [mul_pow, mul_right_comm, ← pow_succ, Nat.sub_add_cancel hpos]
  rw [hpow]
  refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left hbase.1 _) hbase.2)
  rcases eq_or_lt_of_le hn with rfl | hn3
  · norm_num
  rcases eq_or_lt_of_le (show 3 ≤ n from hn3) with rfl | hn4
  · norm_num
  rcases eq_or_lt_of_le (show 4 ≤ n from hn4) with rfl | hn5
  · norm_num
  set m := n - 1 with hm_def
  have hm4 : 4 ≤ m := by omega
  have hnm : n = m + 1 := by omega
  rw [hnm]
  have hq : (m + 1) * (m + 2) ≤ 20 ^ (m - 1) := quad_le_twenty_pow_caseA m hm4
  have he : (m + 1) * (m - 1) ≤ 2 ^ m - 1 := exp_le_two_pow_sub_one_caseA m hm4
  calc ((m + 1) * (m + 1 + 1)) ^ (m + 1)
      ≤ (20 ^ (m - 1)) ^ (m + 1) := Nat.pow_le_pow_left hq _
    _ = 20 ^ ((m + 1) * (m - 1)) := by rw [← pow_mul, mul_comm]
    _ ≤ 20 ^ (2 ^ m - 1) := Nat.pow_le_pow_right (by omega) he
    _ ≤ 20 ^ (2 ^ m - 1) * 4 := Nat.le_mul_of_pos_right _ (by omega)

private lemma quad_le_twenty_pow_caseB (k : ℕ) (hk : 4 ≤ k) :
    k * (k + 1) ≤ 20 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [hsub, pow_succ]
    nlinarith

private lemma exp_le_two_pow_sub_two_caseB (k : ℕ) (hk : 4 ≤ k) :
    2 * k * (k - 3) ≤ 2 ^ k - 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4 : 4 * m ≤ 2 ^ m := four_mul_le_two_pow m hm
    have hsub : m + 1 - 3 = (m - 3) + 1 := by omega
    rw [hsub, pow_succ]
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 3 := ⟨m - 3, by omega⟩
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hmul : 2 * (r + 3 + 1) * (r + 1) + 4 = 2 * (r + 3) * r + 4 * (r + 3) := by ring
    omega

private lemma caseB_nat_ineq {A B0 k : ℕ}
    (hAB : (A = 4 ∧ B0 = 8) ∨ (A = 5 ∧ B0 = 4)) (hk : 1 ≤ k) :
    (k * (k + 1)) ^ (2 * k) ≤ A ^ (2 ^ k - 1) * B0 ^ (2 ^ k - 2) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases eq_or_lt_of_le (show 2 ≤ k from hk2) with rfl | hk3
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  rcases eq_or_lt_of_le (show 3 ≤ k from hk3) with rfl | hk4
  · rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  have hbase : 20 ≤ A * B0 ∧ 4 ≤ A := by
    rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have h2 : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow : A ^ (2 ^ k - 1) * B0 ^ (2 ^ k - 2) = (A * B0) ^ (2 ^ k - 2) * A := by
    have hsub : 2 ^ k - 1 = (2 ^ k - 2) + 1 := by omega
    rw [hsub, pow_succ, mul_pow, mul_right_comm]
  rw [hpow]
  refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_left hbase.1 _) hbase.2)
  have h1 : k * (k + 1) ≤ 20 ^ (k - 3) := quad_le_twenty_pow_caseB k hk4
  have h2e : 2 * k * (k - 3) ≤ 2 ^ k - 2 := exp_le_two_pow_sub_two_caseB k hk4
  calc (k * (k + 1)) ^ (2 * k)
      ≤ (20 ^ (k - 3)) ^ (2 * k) := Nat.pow_le_pow_left h1 _
    _ = 20 ^ (2 * k * (k - 3)) := by rw [← pow_mul, mul_comm]
    _ ≤ 20 ^ (2 ^ k - 2) := Nat.pow_le_pow_right (by omega) h2e
    _ ≤ 20 ^ (2 ^ k - 2) * 4 := Nat.le_mul_of_pos_right _ (by omega)

/-- **Lemma 1 (Sharp Tail-Product Bound in `ℚ`).**
Eliminates the extra `n`-factor from Nielsen's `prod_lemma` using strong induction
and harmonic splitting. -/
theorem prod_lemma_sharp :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ {A B0 : ℕ} {B c0 : ℚ},
      ((A = 4 ∧ B0 = 8) ∨ (A = 5 ∧ B0 = 4)) →
      (B0 : ℚ) ≤ B → 0 < c0 → c0 ≤ 1 →
      ∀ (z : ℕ → ℚ),
        (∀ i < n, 1 ≤ z i) →
        (∀ i j, i ≤ j → j < n → z i ≤ z j) →
        c0 < ∑ i ∈ Finset.range n, 1 / z i →
        (∀ k, 1 ≤ k → k < n →
          1 / (B * ∏ i ∈ Finset.range k, z i) <
            ∑ i ∈ Finset.Ico k n, 1 / z i) →
        ∏ i ∈ Finset.range n, z i < (1 / B) * ((A : ℚ) * B / c0) ^ (2 ^ (n - 1)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn A B0 B c0 hAB hB hc0_pos hc0_le z hz1 hz_mono hsum0 hsumk
    have hA_ge4 : (4 : ℚ) ≤ A := by
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hB0_ge4 : (4 : ℚ) ≤ B0 := by
      rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have hB_pos : 0 < B := by linarith
    have hA_pos : (0 : ℚ) < A := by linarith
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp only [Finset.range_one, Finset.prod_singleton, Finset.sum_singleton,
        Nat.sub_self, pow_zero, pow_one] at hsum0 ⊢
      have hz0_pos : 0 < z 0 := by linarith [hz1 0 (by omega)]
      have h1 : z 0 < 1 / c0 := by
        rw [lt_div_iff₀ hc0_pos]
        rw [lt_div_iff₀ hz0_pos] at hsum0
        linarith
      have h2 : 1 / c0 < (1 / B) * ((A : ℚ) * B / c0) := by
        have : (1 / B) * ((A : ℚ) * B / c0) = (A : ℚ) / c0 := by field_simp
        rw [this]
        exact div_lt_div_of_pos_right (by linarith) hc0_pos
      linarith
    have hn_ge2 : 2 ≤ n := hn2
    obtain ⟨i0, hi0_lt, hi0_gt⟩ := exists_harmonic_gt hc0_pos hsum0
    set k := i0 + 1 with hk_def
    have hk_ge1 : 1 ≤ k := by omega
    have hk_le : k ≤ n := by omega
    have hz_i0_pos : 0 < z i0 := by linarith [hz1 i0 hi0_lt]
    have hkk_pos : (0 : ℚ) < ((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by positivity
    have hzk_lt : z i0 < (((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) / c0 := by
      rw [lt_div_iff₀ hc0_pos]
      have hcast : (((i0 + 1 : ℕ) : ℚ) * ((i0 + 2 : ℕ) : ℚ)) =
          ((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ) := by
        rw [hk_def]
      rw [hcast] at hi0_gt
      rw [div_lt_div_iff₀ hkk_pos hz_i0_pos] at hi0_gt
      linarith
    set Pk : ℚ := ∏ i ∈ Finset.range k, z i with hPk_def
    have hPk_ge1 : 1 ≤ Pk :=
      Finset.one_le_prod fun i hi => hz1 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk_le)
    have hPk_pos : 0 < Pk := by linarith
    have hPk_lt : Pk < ((((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) / c0) ^ k := by
      calc Pk = ∏ i ∈ Finset.range k, z i := rfl
        _ ≤ ∏ _i ∈ Finset.range k, z i0 := by
          apply Finset.prod_le_prod
          · intro i hi; linarith [hz1 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk_le)]
          · intro i hi
            exact hz_mono i i0 (by have := Finset.mem_range.1 hi; omega) hi0_lt
        _ = (z i0) ^ k := by simp
        _ < ((((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) / c0) ^ k :=
          pow_lt_pow_left₀ hzk_lt (by linarith) (by omega)
    rcases eq_or_lt_of_le hk_le with hkn | hk_lt
    · have hPk_eq : ∏ i ∈ Finset.range n, z i = Pk := by rw [hPk_def, hkn]
      rw [hPk_eq]
      have hnat : ((n * (n + 1)) ^ n : ℚ) ≤ (A : ℚ) ^ (2 ^ (n - 1)) * (B0 : ℚ) ^ (2 ^ (n - 1) - 1) := by
        exact_mod_cast caseA_nat_ineq hAB hn_ge2
      have hB_pow : (B0 : ℚ) ^ (2 ^ (n - 1) - 1) ≤ B ^ (2 ^ (n - 1) - 1) :=
        pow_le_pow_left₀ (by linarith) hB _
      have hc0_pow : (1 / c0) ^ n ≤ (1 / c0) ^ (2 ^ (n - 1)) := by
        have h1c : 1 ≤ 1 / c0 := by rw [one_le_div hc0_pos]; exact hc0_le
        exact pow_le_pow_right₀ h1c (nat_le_two_pow_pred n hn_ge2)
      have hrhs_eq : (1 / B) * ((A : ℚ) * B / c0) ^ (2 ^ (n - 1)) =
          (A : ℚ) ^ (2 ^ (n - 1)) * B ^ (2 ^ (n - 1) - 1) * (1 / c0) ^ (2 ^ (n - 1)) := by
        have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
        rw [div_eq_mul_one_div ((A : ℚ) * B) c0, mul_pow, mul_pow]
        have hBsplit : B ^ (2 ^ (n - 1)) = B * B ^ (2 ^ (n - 1) - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        rw [hBsplit]
        field_simp
      rw [hrhs_eq]
      have hPk_lt' : Pk < ((n * (n + 1)) ^ n : ℚ) * (1 / c0) ^ n := by
        rw [hkn] at hPk_lt
        have hrew : ((((n : ℕ) : ℚ) * ((n + 1 : ℕ) : ℚ)) / c0) ^ n =
            ((n * (n + 1)) ^ n : ℚ) * (1 / c0) ^ n := by
          rw [div_eq_mul_one_div, mul_pow]
          push_cast
          ring
        linarith
      refine lt_of_lt_of_le hPk_lt' ?_
      have hcomb : ((n * (n + 1)) ^ n : ℚ) ≤ (A : ℚ) ^ (2 ^ (n - 1)) * B ^ (2 ^ (n - 1) - 1) :=
        le_trans hnat (mul_le_mul_of_nonneg_left hB_pow (by positivity))
      exact mul_le_mul hcomb hc0_pow (by positivity) (by positivity)
    · set m := n - k with hm_def
      have hm_ge1 : 1 ≤ m := by omega
      have hm_lt : m < n := by omega
      set B' : ℚ := B * Pk with hB'_def
      set c0' : ℚ := 1 / B' with hc0'_def
      have hB'_ge : (B0 : ℚ) ≤ B' := by nlinarith
      have hB'_pos : 0 < B' := by linarith
      have hc0'_pos : 0 < c0' := by positivity
      have hc0'_le : c0' ≤ 1 := by
        rw [hc0'_def, div_le_one hB'_pos]
        linarith
      have hsum0' : c0' < ∑ j ∈ Finset.range m, 1 / z (k + j) := by
        have hshift : ∑ j ∈ Finset.range m, 1 / z (k + j) = ∑ i ∈ Finset.Ico k n, 1 / z i := by
          rw [Finset.sum_Ico_eq_sum_range]
        rw [hshift, hc0'_def, hB'_def]
        exact hsumk k hk_ge1 hk_lt
      have hsumk' : ∀ r, 1 ≤ r → r < m →
          1 / (B' * ∏ j ∈ Finset.range r, z (k + j)) <
            ∑ j ∈ Finset.Ico r m, 1 / z (k + j) := by
        intro r hr1 hrm
        have hprod_eq : B' * ∏ j ∈ Finset.range r, z (k + j) =
            B * ∏ i ∈ Finset.range (k + r), z i := by
          rw [hB'_def, mul_assoc, hPk_def, ← Finset.prod_range_add z k r]
        have hsum_eq : ∑ j ∈ Finset.Ico r m, 1 / z (k + j) =
            ∑ i ∈ Finset.Ico (k + r) n, 1 / z i := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
          have hsub : n - (k + r) = m - r := by omega
          rw [hsub]
          apply Finset.sum_congr rfl
          intro t _
          ring_nf
        rw [hprod_eq, hsum_eq]
        exact hsumk (k + r) (by omega) (by omega)
      have htail := ih m hm_lt hm_ge1 hAB hB'_ge hc0'_pos hc0'_le (fun j => z (k + j))
        (fun j hj => hz1 (k + j) (by omega))
        (fun i j hij hj => hz_mono (k + i) (k + j) (by omega) (by omega))
        hsum0' hsumk'
      have hprod_split : ∏ i ∈ Finset.range n, z i = Pk * ∏ j ∈ Finset.range m, z (k + j) := by
        have hadd : k + m = n := by omega
        rw [← hadd, Finset.prod_range_add, hPk_def]
      rw [hprod_split]
      have hstep1 : Pk * ∏ j ∈ Finset.range m, z (k + j) <
          (1 / B) * ((A : ℚ) * B ^ 2 * Pk ^ 2) ^ (2 ^ (m - 1)) := by
        have hmul := mul_lt_mul_of_pos_left htail hPk_pos
        have hsimp : Pk * ((1 / B') * ((A : ℚ) * B' / c0') ^ (2 ^ (m - 1))) =
            (1 / B) * ((A : ℚ) * B ^ 2 * Pk ^ 2) ^ (2 ^ (m - 1)) := by
          rw [hc0'_def, hB'_def]
          field_simp
        linarith
      have hbase_le : (A : ℚ) * B ^ 2 * Pk ^ 2 ≤ ((A : ℚ) * B / c0) ^ (2 ^ k) := by
        have hnat : ((k * (k + 1)) ^ (2 * k) : ℚ) ≤ (A : ℚ) ^ (2 ^ k - 1) * (B0 : ℚ) ^ (2 ^ k - 2) := by
          exact_mod_cast caseB_nat_ineq hAB hk_ge1
        have hB_pow : (B0 : ℚ) ^ (2 ^ k - 2) ≤ B ^ (2 ^ k - 2) :=
          pow_le_pow_left₀ (by linarith) hB _
        have hc0_pow : (1 / c0) ^ (2 * k) ≤ (1 / c0) ^ (2 ^ k) := by
          have h1c : 1 ≤ 1 / c0 := by rw [one_le_div hc0_pos]; exact hc0_le
          exact pow_le_pow_right₀ h1c (two_mul_le_two_pow k hk_ge1)
        have hPk2_lt : Pk ^ 2 ≤ ((k * (k + 1)) ^ (2 * k) : ℚ) * (1 / c0) ^ (2 * k) := by
          have hsq : Pk ^ 2 ≤ (((((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) / c0) ^ k) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (le_of_lt hPk_lt) 2
          have hrew : (((((k : ℕ) : ℚ) * ((k + 1 : ℕ) : ℚ)) / c0) ^ k) ^ 2 =
              ((k * (k + 1)) ^ (2 * k) : ℚ) * (1 / c0) ^ (2 * k) := by
            rw [← pow_mul, mul_comm k 2, div_eq_mul_one_div, mul_pow]
            push_cast
            ring
          linarith
        have hPk2_bound : Pk ^ 2 ≤ (A : ℚ) ^ (2 ^ k - 1) * B ^ (2 ^ k - 2) * (1 / c0) ^ (2 ^ k) := by
          refine le_trans hPk2_lt ?_
          have hcomb : ((k * (k + 1)) ^ (2 * k) : ℚ) ≤ (A : ℚ) ^ (2 ^ k - 1) * B ^ (2 ^ k - 2) :=
            le_trans hnat (mul_le_mul_of_nonneg_left hB_pow (by positivity))
          exact mul_le_mul hcomb hc0_pow (by positivity) (by positivity)
        have h2k_ge2 : 2 ≤ 2 ^ k := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk_ge1
        have hrhs_id : ((A : ℚ) * B / c0) ^ (2 ^ k) =
            (A : ℚ) * B ^ 2 * ((A : ℚ) ^ (2 ^ k - 1) * B ^ (2 ^ k - 2) * (1 / c0) ^ (2 ^ k)) := by
          rw [div_eq_mul_one_div, mul_pow, mul_pow]
          have hA_split : (A : ℚ) ^ (2 ^ k) = (A : ℚ) * (A : ℚ) ^ (2 ^ k - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ 2 ^ k), pow_succ']
          have hB_split : B ^ (2 ^ k) = B ^ 2 * B ^ (2 ^ k - 2) := by
            conv_lhs => rw [← Nat.sub_add_cancel h2k_ge2, pow_add, mul_comm]
          rw [hA_split, hB_split]
          ring
        rw [hrhs_id]
        exact mul_le_mul_of_nonneg_left hPk2_bound (by positivity)
      have hpow_comb : ((A : ℚ) * B ^ 2 * Pk ^ 2) ^ (2 ^ (m - 1)) ≤
          ((A : ℚ) * B / c0) ^ (2 ^ (n - 1)) := by
        calc ((A : ℚ) * B ^ 2 * Pk ^ 2) ^ (2 ^ (m - 1))
            ≤ (((A : ℚ) * B / c0) ^ (2 ^ k)) ^ (2 ^ (m - 1)) :=
              pow_le_pow_left₀ (by positivity) hbase_le _
          _ = ((A : ℚ) * B / c0) ^ (2 ^ k * 2 ^ (m - 1)) := by rw [← pow_mul]
          _ = ((A : ℚ) * B / c0) ^ (2 ^ (n - 1)) := by
            rw [← pow_add]
            congr 2
            omega
      exact lt_of_lt_of_le hstep1 (mul_le_mul_of_nonneg_left hpow_comb (by positivity))

end PureRationalTools

section InfF1Master

private lemma odd_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact odd_one
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma padicValNat_finset_prod {ι : Type*} [DecidableEq ι] {q : ℕ} [Fact q.Prime]
    (s : Finset ι) (f : ι → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    padicValNat q (∏ i ∈ s, f i) = ∑ i ∈ s, padicValNat q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat]
    have ha : f a ≠ 0 := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht_prod : ∏ i ∈ t, f i ≠ 0 := Finset.prod_ne_zero_iff.2 ht
    rw [padicValNat.mul ha ht_prod, ih ht]

/-- Cross-multiplied integer identity for `r(p, e) * ∏_{s ∈ S} s / (s - 1) = u / v`. -/
lemma inf_F1_nat_eq {p e u v : ℕ} {S : Finset ℕ}
    (_hp : p.Prime) (_hu : 0 < u) (hv : 0 < v)
    (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = (u : ℚ) / v) :
    v * σ 1 (p ^ e) * ∏ s ∈ S, s = u * (1 + p ^ e) * ∏ s ∈ S, (s - 1) := by
  have hden_S : (∏ s ∈ S, ((s : ℚ) - 1)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.2
    intro s hs
    have : (2 : ℚ) ≤ s := by exact_mod_cast (hS s hs).1.two_le
    linarith
  have hprod_div : ∏ s ∈ S, (s : ℚ) / (s - 1) = (∏ s ∈ S, (s : ℚ)) / (∏ s ∈ S, ((s : ℚ) - 1)) := by
    rw [Finset.prod_div_distrib]
  unfold ratio at heq
  rw [hprod_div] at heq
  have h1p : (1 : ℚ) + (p : ℚ) ^ e ≠ 0 := by positivity
  have hvq : (v : ℚ) ≠ 0 := by positivity
  have hq : (v : ℚ) * (σ 1 (p ^ e) : ℚ) * (∏ s ∈ S, (s : ℚ)) =
      (u : ℚ) * (1 + (p : ℚ) ^ e) * (∏ s ∈ S, ((s : ℚ) - 1)) := by
    rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero h1p hden_S) hvq] at heq
    linarith
  have hcast_sub : ∏ s ∈ S, ((s : ℚ) - 1) = ((∏ s ∈ S, (s - 1) : ℕ) : ℚ) := by
    push_cast
    apply Finset.prod_congr rfl
    intro s hs
    have hs1 : 1 ≤ s := (hS s hs).1.one_lt.le
    exact (Nat.cast_sub hs1).symm
  have hcast_K : ∏ s ∈ S, (s : ℚ) = ((∏ s ∈ S, s : ℕ) : ℚ) := by push_cast; rfl
  rw [hcast_sub, hcast_K] at hq
  exact_mod_cast hq

/-- 2-adic exponential lower bound: if `v` is odd and `ratio p e * ∏_{s ∈ S} s/(s-1) = u/v`
for odd prime `p`, `e ≥ 2`, and odd primes `S`, then `e` is odd and
`2 ^ (S.card + 1 + padicValNat 2 u) ≤ e + 1`. -/
theorem inf_F1_two_adic {p e u v : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he2 : 2 ≤ e)
    (hu : 0 < u) (hv : 0 < v) (hv_odd : v % 2 = 1)
    (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = (u : ℚ) / v) :
    Odd e ∧ 2 ^ (S.card + 1 + padicValNat 2 u) ≤ e + 1 := by
  have hnat := inf_F1_nat_eq hp hu hv hS heq
  have hσ_pos : 0 < σ 1 (p ^ e) := by
    rw [ArithmeticFunction.sigma_apply]
    have h1 : 1 ∈ (p ^ e).divisors := Nat.one_mem_divisors.2 (pow_ne_zero e hp.ne_zero)
    have hle : 1 ^ 1 ≤ ∑ d ∈ (p ^ e).divisors, d ^ 1 :=
      Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
    omega
  have hK_pos : 0 < ∏ s ∈ S, s :=
    Finset.prod_pos fun s hs => (hS s hs).1.pos
  have hPhi_pos : 0 < ∏ s ∈ S, (s - 1) :=
    Finset.prod_pos fun s hs => by have := (hS s hs).1.two_le; omega
  have hK_odd : (∏ s ∈ S, s) % 2 = 1 :=
    Nat.odd_iff.1 (odd_finset_prod S id fun s hs => (hS s hs).1.odd_of_ne_two (hS s hs).2)
  have hv2_lhs : padicValNat 2 (v * σ 1 (p ^ e) * ∏ s ∈ S, s) = padicValNat 2 (σ 1 (p ^ e)) := by
    rw [padicValNat.mul (Nat.mul_pos hv hσ_pos).ne' hK_pos.ne',
        padicValNat.mul hv.ne' hσ_pos.ne',
        padicValNat_two_of_mod_two hv_odd,
        padicValNat_two_of_mod_two hK_odd, zero_add, add_zero]
  have hv2_rhs : padicValNat 2 (u * (1 + p ^ e) * ∏ s ∈ S, (s - 1)) =
      padicValNat 2 u + padicValNat 2 (1 + p ^ e) + ∑ s ∈ S, padicValNat 2 (s - 1) := by
    have h1p_ne : 1 + p ^ e ≠ 0 := by omega
    rw [padicValNat.mul (Nat.mul_pos hu (Nat.pos_of_ne_zero h1p_ne)).ne' hPhi_pos.ne',
        padicValNat.mul hu.ne' h1p_ne,
        padicValNat_finset_prod S (fun s => s - 1) (fun s hs => by have := (hS s hs).1.two_le; omega)]
  have hv2_eq : padicValNat 2 (σ 1 (p ^ e)) =
      padicValNat 2 u + padicValNat 2 (1 + p ^ e) + ∑ s ∈ S, padicValNat 2 (s - 1) := by
    rw [← hv2_lhs, hnat, hv2_rhs]
  have hsum_ge : S.card ≤ ∑ s ∈ S, padicValNat 2 (s - 1) := by
    calc S.card = ∑ _s ∈ S, 1 := by simp
      _ ≤ ∑ s ∈ S, padicValNat 2 (s - 1) := by
        apply Finset.sum_le_sum
        intro s hs
        have hodd : Odd s := (hS s hs).1.odd_of_ne_two (hS s hs).2
        have h2s : 2 ∣ s - 1 := by
          obtain ⟨k, hk⟩ := hodd
          exact ⟨k, by omega⟩
        have hne : s - 1 ≠ 0 := by have := (hS s hs).1.two_le; omega
        exact one_le_padicValNat_of_dvd hne h2s
  have hsub := padicValNat_sigma_sub_one_add_pow hp (by omega : 0 < e)
  simp only [hp2, ↓reduceIte] at hsub
  have hv2_diff : (padicValNat 2 (σ 1 (p ^ e)) : ℤ) - padicValNat 2 (1 + p ^ e) =
      (padicValNat 2 u : ℤ) + (∑ s ∈ S, padicValNat 2 (s - 1) : ℕ) := by
    omega
  rw [hv2_diff] at hsub
  by_cases hev : Even e
  · simp only [hev, ↓reduceIte] at hsub
    omega
  · have hodd_e : Odd e := Nat.not_even_iff_odd.1 hev
    simp only [hev, ↓reduceIte] at hsub
    have hv2_ge : S.card + 1 + padicValNat 2 u ≤ padicValNat 2 (e + 1) := by omega
    have hdvd : 2 ^ padicValNat 2 (e + 1) ∣ e + 1 := pow_padicValNat_dvd
    have hle1 : 2 ^ padicValNat 2 (e + 1) ≤ e + 1 := Nat.le_of_dvd (by omega) hdvd
    have hle2 : 2 ^ (S.card + 1 + padicValNat 2 u) ≤ 2 ^ padicValNat 2 (e + 1) :=
      Nat.pow_le_pow_right (by omega) hv2_ge
    exact ⟨hodd_e, le_trans hle2 hle1⟩

/-- **Master `|F| = 1` Elimination Inequality (Pure `ℚ`, zero `Real.log`).**
Under non-degeneracy of every prefix defect `b * Φ_k ≠ a * K_k` on the sorted list of `S`,
there exists a crossing index `1 ≤ n ≤ S.card` such that
`(p ^ (2 ^ (n + 1 + v₂(u))) - 1 : ℚ) < (p + 1) * (A * b^2 / (b - a)) ^ (2 ^ (n - 1))`. -/
theorem inf_F1_master {p e u v A B0 : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he2 : 2 ≤ e)
    (hu : 0 < u) (hv : 0 < v) (hv_odd : v % 2 = 1)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = (u : ℚ) / v)
    (hAB : (A = 4 ∧ B0 = 8) ∨ (A = 5 ∧ B0 = 4))
    (hba : v * p < u * (p - 1))
    (hB0 : B0 ≤ u * (p - 1))
    (hnondeg : ∀ k, 1 ≤ k → k ≤ (S.sort (· ≤ ·)).length →
      u * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1) ≠
        v * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]!) :
    ∃ n, 1 ≤ n ∧ n ≤ S.card ∧
      u * (p - 1) * (∏ i ∈ Finset.range n, ((S.sort (· ≤ ·))[i]! - 1)) <
        v * p * (∏ i ∈ Finset.range n, (S.sort (· ≤ ·))[i]!) ∧
      ((p : ℚ) ^ (2 ^ (n + 1 + padicValNat 2 u)) - 1) <
        ((p : ℚ) + 1) *
          ((A : ℚ) * ((u * (p - 1) : ℕ) : ℚ) ^ 2 / ((u * (p - 1) - v * p : ℕ) : ℚ)) ^ (2 ^ (n - 1)) := by
  set L := S.sort (· ≤ ·) with hL_def
  set m := S.card with hm_def
  have hL_len : L.length = m := Finset.length_sort _
  have hm_pos : 1 ≤ m := Finset.Nonempty.card_pos hS_ne
  set b := u * (p - 1) with hb_def
  set a := v * p with ha_def
  have hb_nat_pos : 0 < b := Nat.mul_pos hu (by have := hp.two_le; omega)
  have ha_nat_pos : 0 < a := Nat.mul_pos hv hp.pos
  have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb_nat_pos
  have ha_pos : (0 : ℚ) < a := by exact_mod_cast ha_nat_pos
  have hL_mem : ∀ i < m, L[i]! ∈ S := by
    intro i hi
    have hi' : i < L.length := by omega
    rw [getElem!_pos L i hi']
    exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
  have hL_ge3 : ∀ i < m, 3 ≤ L[i]! := by
    intro i hi
    have ⟨hp_s, hs2⟩ := hS _ (hL_mem i hi)
    have := hp_s.two_le
    omega
  have hL_mono : ∀ i j, i ≤ j → j < m → L[i]! ≤ L[j]! := by
    intro i j hij hj
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    rw [getElem!_pos L i hi', getElem!_pos L j hj']
    have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.1 hpw i j hi' hj' hlt
  have hprod_S : ∀ (f : ℕ → ℚ), ∏ s ∈ S, f s = ∏ i ∈ Finset.range m, f (L[i]!) := by
    intro f
    have hnodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    symm
    refine Finset.prod_bij (fun i _ => L[i]!) (fun i hi => hL_mem i (Finset.mem_range.1 hi)) ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      have hi' : i < L.length := by have := Finset.mem_range.1 hi; omega
      have hj' : j < L.length := by have := Finset.mem_range.1 hj; omega
      rw [getElem!_pos L i hi', getElem!_pos L j hj'] at hij
      exact (List.Nodup.getElem_inj_iff hnodup).1 hij
    · intro s hs
      have hmem : s ∈ L := (Finset.mem_sort (· ≤ ·)).2 hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hmem
      exact ⟨i, Finset.mem_range.2 (by omega), by rw [getElem!_pos L i hi]⟩
  let K : ℕ → ℕ := fun k => ∏ i ∈ Finset.range k, L[i]!
  let Φ : ℕ → ℕ := fun k => ∏ i ∈ Finset.range k, (L[i]! - 1)
  have hK_pos : ∀ k ≤ m, 0 < K k := fun k hk =>
    Finset.prod_pos fun i hi => by have := hL_ge3 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk); omega
  have hΦ_pos : ∀ k ≤ m, 0 < Φ k := fun k hk =>
    Finset.prod_pos fun i hi => by have := hL_ge3 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk); omega
  have hrat_prefix : ∀ k ≤ m,
      ∏ i ∈ Finset.range k, ((L[i]! : ℚ) / ((L[i]! : ℚ) - 1)) = (K k : ℚ) / (Φ k : ℚ) := by
    intro k hk
    rw [Finset.prod_div_distrib]
    congr 1
    · simp [K]
    · simp only [Φ, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro i hi
      have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hk)
      exact (Nat.cast_sub (by omega : 1 ≤ L[i]!)).symm
  have hKm_gt : b * Φ m < a * K m := by
    have hlt := ratio_lt_limit hp e
    have hprod_pos : (0 : ℚ) < ∏ s ∈ S, (s : ℚ) / (s - 1) := by
      apply Finset.prod_pos
      intro s hs
      have hs2 : (2 : ℚ) ≤ s := by exact_mod_cast (hS s hs).1.two_le
      exact div_pos (by linarith) (by linarith)
    have hmul : (u : ℚ) / v < ((p : ℚ) / (p - 1)) * ∏ s ∈ S, (s : ℚ) / (s - 1) := by
      rw [← heq]
      exact mul_lt_mul_of_pos_right hlt hprod_pos
    rw [hprod_S, hrat_prefix m le_rfl] at hmul
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hvq : (0 : ℚ) < v := by positivity
    have hΦq : (0 : ℚ) < Φ m := by exact_mod_cast hΦ_pos m le_rfl
    have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    have hq : (u : ℚ) * ((p : ℚ) - 1) * (Φ m : ℚ) < (v : ℚ) * (p : ℚ) * (K m : ℚ) := by
      rw [div_mul_div_comm, div_lt_div_iff₀ hvq (mul_pos hp_sub hΦq)] at hmul
      linarith
    have hcast_p : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_lt.le
    rw [← hcast_p] at hq
    exact_mod_cast hq
  have hex : ∃ k, b * Φ k < a * K k := ⟨m, hKm_gt⟩
  classical
  set n := Nat.find hex with hn_def
  have hn_spec : b * Φ n < a * K n := Nat.find_spec hex
  have hn_le_m : n ≤ m := Nat.find_min' hex hKm_gt
  have hn_ge1 : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0] at hn_spec
    simp only [K, Φ, Finset.range_zero, Finset.prod_empty, mul_one] at hn_spec
    omega
  have hlt_before : ∀ k < n, a * K k < b * Φ k := by
    intro k hk
    have hle : a * K k ≤ b * Φ k := not_lt.1 (Nat.find_min hex hk)
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
    · simp only [K, Φ, Finset.range_zero, Finset.prod_empty, mul_one]; exact hba
    · exact lt_of_le_of_ne hle (Ne.symm (hnondeg k hk_pos (by omega)))
  let z : ℕ → ℚ := fun i => ((L[i]! - 1 : ℕ) : ℚ)
  have hz1 : ∀ i < n, 1 ≤ z i := by
    intro i hi
    have h3 := hL_ge3 i (lt_of_lt_of_le hi hn_le_m)
    simp only [z]
    exact_mod_cast (by omega : 1 ≤ L[i]! - 1)
  have hz_mono : ∀ i j, i ≤ j → j < n → z i ≤ z j := by
    intro i j hij hj
    simp only [z]
    have hle := hL_mono i j hij (lt_of_lt_of_le hj hn_le_m)
    exact_mod_cast Nat.sub_le_sub_right hle 1
  have htail_sum : ∀ k < n,
      (((b * Φ k - a * K k : ℕ) : ℚ)) / ((b : ℚ) * (Φ k : ℚ)) <
        ∑ i ∈ Finset.Ico k n, 1 / z i := by
    intro k hk
    have hkm : k ≤ m := le_trans (le_of_lt hk) hn_le_m
    have hKn_pos : (0 : ℚ) < K n := by exact_mod_cast hK_pos n hn_le_m
    have hΦk_pos : (0 : ℚ) < Φ k := by exact_mod_cast hΦ_pos k hkm
    have hKk_pos : (0 : ℚ) < K k := by exact_mod_cast hK_pos k hkm
    have hIco_prod : ∏ i ∈ Finset.Ico k n, (1 - (1 : ℚ) / (L[i]! : ℚ)) =
        ((Φ n : ℚ) * (K k : ℚ)) / ((K n : ℚ) * (Φ k : ℚ)) := by
      have hsub : ∀ i ∈ Finset.Ico k n, 1 - (1 : ℚ) / (L[i]! : ℚ) =
          (((L[i]! - 1 : ℕ) : ℚ)) / (L[i]! : ℚ) := by
        intro i hi
        have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hn_le_m)
        have hcast : ((L[i]! - 1 : ℕ) : ℚ) = (L[i]! : ℚ) - 1 := Nat.cast_sub (by omega)
        rw [hcast]
        have hne : (L[i]! : ℚ) ≠ 0 := by exact_mod_cast (by omega : L[i]! ≠ 0)
        field_simp
      rw [Finset.prod_congr rfl hsub, Finset.prod_div_distrib]
      have hΦ_split : (Φ n : ℚ) = (Φ k : ℚ) * ∏ i ∈ Finset.Ico k n, ((L[i]! - 1 : ℕ) : ℚ) := by
        simp only [Φ, Nat.cast_prod]
        rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt hk)]
      have hK_split : (K n : ℚ) = (K k : ℚ) * ∏ i ∈ Finset.Ico k n, (L[i]! : ℚ) := by
        simp only [K, Nat.cast_prod]
        rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt hk)]
      rw [hΦ_split, hK_split]
      have hden_ne : (∏ i ∈ Finset.Ico k n, (L[i]! : ℚ)) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro i hi
        have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hn_le_m)
        exact_mod_cast (by omega : L[i]! ≠ 0)
      field_simp
    have hprod_lt : ((Φ n : ℚ) * (K k : ℚ)) / ((K n : ℚ) * (Φ k : ℚ)) <
        ((a : ℚ) * (K k : ℚ)) / ((b : ℚ) * (Φ k : ℚ)) := by
      rw [div_lt_div_iff₀ (mul_pos hKn_pos hΦk_pos) (mul_pos hb_pos hΦk_pos)]
      have hspec_q : (b : ℚ) * (Φ n : ℚ) < (a : ℚ) * (K n : ℚ) := by exact_mod_cast hn_spec
      have hpos_mul : 0 < (K k : ℚ) * (Φ k : ℚ) := mul_pos hKk_pos hΦk_pos
      have h1 : (b : ℚ) * (Φ n : ℚ) * ((K k : ℚ) * (Φ k : ℚ)) <
          (a : ℚ) * (K n : ℚ) * ((K k : ℚ) * (Φ k : ℚ)) :=
        mul_lt_mul_of_pos_right hspec_q hpos_mul
      linarith
    have hbern := one_sub_sum_le_prod_one_sub (Finset.Ico k n) (fun i => (1 : ℚ) / (L[i]! : ℚ))
      (fun i hi => by
        have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hn_le_m)
        positivity)
      (fun i hi => by
        have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hn_le_m)
        have hpos : (0 : ℚ) < L[i]! := by exact_mod_cast (by omega : 0 < L[i]!)
        rw [div_le_one hpos]
        exact_mod_cast (by omega : 1 ≤ L[i]!))
    have hsum_gt_s : 1 - ((a : ℚ) * (K k : ℚ)) / ((b : ℚ) * (Φ k : ℚ)) <
        ∑ i ∈ Finset.Ico k n, (1 : ℚ) / (L[i]! : ℚ) := by
      linarith
    have hsum_le_z : ∑ i ∈ Finset.Ico k n, (1 : ℚ) / (L[i]! : ℚ) ≤
        ∑ i ∈ Finset.Ico k n, 1 / z i := by
      apply Finset.sum_le_sum
      intro i hi
      have h3 := hL_ge3 i (lt_of_lt_of_le (Finset.mem_Ico.1 hi).2 hn_le_m)
      simp only [z]
      exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < L[i]! - 1))
        (by exact_mod_cast (by omega : L[i]! - 1 ≤ L[i]!))
    have hdiff_eq : 1 - ((a : ℚ) * (K k : ℚ)) / ((b : ℚ) * (Φ k : ℚ)) =
        (((b * Φ k - a * K k : ℕ) : ℚ)) / ((b : ℚ) * (Φ k : ℚ)) := by
      have hle_k : a * K k ≤ b * Φ k := le_of_lt (hlt_before k hk)
      have hcast : ((b * Φ k - a * K k : ℕ) : ℚ) = (b : ℚ) * (Φ k : ℚ) - (a : ℚ) * (K k : ℚ) := by
        rw [Nat.cast_sub hle_k]; push_cast; ring
      rw [hcast]
      field_simp
    linarith
  set c0 : ℚ := ((b - a : ℕ) : ℚ) / (b : ℚ) with hc0_def
  have hc0_pos : 0 < c0 := by
    rw [hc0_def]
    exact div_pos (by exact_mod_cast (by omega : 0 < b - a)) hb_pos
  have hc0_le : c0 ≤ 1 := by
    rw [hc0_def, div_le_one hb_pos]
    exact_mod_cast Nat.sub_le b a
  have hsum0 : c0 < ∑ i ∈ Finset.range n, 1 / z i := by
    have h0 := htail_sum 0 (by omega)
    simp only [K, Φ, Finset.range_zero, Finset.prod_empty, mul_one] at h0
    rw [← Nat.Ico_zero_eq_range]
    simpa [hc0_def] using h0
  have hsumk : ∀ k, 1 ≤ k → k < n →
      1 / ((b : ℚ) * ∏ i ∈ Finset.range k, z i) < ∑ i ∈ Finset.Ico k n, 1 / z i := by
    intro k hk1 hkn
    have hk_lt := htail_sum k hkn
    have hge1 : (1 : ℚ) ≤ ((b * Φ k - a * K k : ℕ) : ℚ) := by
      exact_mod_cast (by have := hlt_before k hkn; omega : 1 ≤ b * Φ k - a * K k)
    have hΦk_eq : ∏ i ∈ Finset.range k, z i = (Φ k : ℚ) := by simp [z, Φ]
    rw [hΦk_eq]
    have hΦk_pos : (0 : ℚ) < Φ k := by exact_mod_cast hΦ_pos k (le_trans (le_of_lt hkn) hn_le_m)
    have hdiv_le : 1 / ((b : ℚ) * (Φ k : ℚ)) ≤
        ((b * Φ k - a * K k : ℕ) : ℚ) / ((b : ℚ) * (Φ k : ℚ)) :=
      div_le_div_of_nonneg_right hge1 (mul_nonneg hb_pos.le hΦk_pos.le)
    linarith
  have hΦn_bound := prod_lemma_sharp n hn_ge1 hAB (by exact_mod_cast hB0) hc0_pos hc0_le
    z hz1 hz_mono hsum0 hsumk
  have hΦn_eq : ∏ i ∈ Finset.range n, z i = (Φ n : ℚ) := by simp [z, Φ]
  rw [hΦn_eq] at hΦn_bound
  have hKn_le_Km : (K n : ℚ) / (Φ n : ℚ) ≤ (K m : ℚ) / (Φ m : ℚ) := by
    rw [← hrat_prefix n hn_le_m, ← hrat_prefix m le_rfl]
    rw [← Finset.prod_range_mul_prod_Ico _ hn_le_m]
    have hpref_nonneg : 0 ≤ ∏ i ∈ Finset.range n, (L[i]! : ℚ) / ((L[i]! : ℚ) - 1) := by
      apply Finset.prod_nonneg
      intro i hi
      have hq3 : (3 : ℚ) ≤ L[i]! := by exact_mod_cast hL_ge3 i (lt_of_lt_of_le (Finset.mem_range.1 hi) hn_le_m)
      exact div_nonneg (by linarith) (by linarith)
    have htail_ge1 : 1 ≤ ∏ i ∈ Finset.Ico n m, (L[i]! : ℚ) / ((L[i]! : ℚ) - 1) := by
      apply Finset.one_le_prod
      intro i hi
      have hq3 : (3 : ℚ) ≤ L[i]! := by exact_mod_cast hL_ge3 i (Finset.mem_Ico.1 hi).2
      rw [one_le_div (by linarith)]
      linarith
    nlinarith
  have hKm_eq : (K m : ℚ) / (Φ m : ℚ) =
      ((b : ℚ) / (a : ℚ)) * (1 + ((p : ℚ) + 1) / ((p : ℚ) ^ (e + 1) - 1)) := by
    rw [← hrat_prefix m le_rfl, ← hprod_S (fun s => (s : ℚ) / ((s : ℚ) - 1))]
    have hrat_pos : (0 : ℚ) < ratio p e := by linarith [one_lt_ratio hp he2]
    have hdef := defect_identity hp e
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hvq : (0 : ℚ) < v := by positivity
    have hcast_p : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := Nat.cast_sub hp.one_lt.le
    have hba_eq : (b : ℚ) / (a : ℚ) = ((u : ℚ) / (v : ℚ)) / ((p : ℚ) / ((p : ℚ) - 1)) := by
      have hb_cast : (b : ℚ) = (u : ℚ) * ((p : ℚ) - 1) := by rw [hb_def]; push_cast; rw [hcast_p]
      have ha_cast : (a : ℚ) = (v : ℚ) * (p : ℚ) := by rw [ha_def]; push_cast; rfl
      rw [hb_cast, ha_cast]
      have : (p : ℚ) - 1 ≠ 0 := by linarith
      have : (p : ℚ) ≠ 0 := by linarith
      field_simp
    rw [hba_eq]
    have hprod_eq : ∏ s ∈ S, (s : ℚ) / (s - 1) = ((u : ℚ) / (v : ℚ)) / ratio p e := by
      rw [eq_div_iff hrat_pos.ne']
      linarith
    rw [hprod_eq, hdef]
    have hpe1 : (1 : ℚ) < (p : ℚ) ^ (e + 1) := one_lt_pow₀ hp1 (by omega)
    have hfac_pos : (0 : ℚ) < 1 + ((p : ℚ) + 1) / ((p : ℚ) ^ (e + 1) - 1) := by
      have : (0 : ℚ) < (p : ℚ) ^ (e + 1) - 1 := by linarith
      positivity
    field_simp
  have hpe_le : (p : ℚ) ^ (e + 1) - 1 ≤ (b : ℚ) * ((p : ℚ) + 1) * (Φ n : ℚ) := by
    have hΦn_pos : (0 : ℚ) < Φ n := by exact_mod_cast hΦ_pos n hn_le_m
    have hpe_pos : (0 : ℚ) < (p : ℚ) ^ (e + 1) - 1 := by
      have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have : (1 : ℚ) < (p : ℚ) ^ (e + 1) := one_lt_pow₀ hp1 (by omega)
      linarith
    have hstep1 : 1 / ((a : ℚ) * (Φ n : ℚ)) ≤ (K n : ℚ) / (Φ n : ℚ) - (b : ℚ) / (a : ℚ) := by
      have h1 : (1 : ℚ) ≤ (K n : ℚ) * (a : ℚ) - (Φ n : ℚ) * (b : ℚ) := by
        have hnat1 : b * Φ n + 1 ≤ a * K n := by omega
        have hq1 : (b : ℚ) * (Φ n : ℚ) + 1 ≤ (a : ℚ) * (K n : ℚ) := by exact_mod_cast hnat1
        linarith
      rw [div_sub_div _ _ hΦn_pos.ne' ha_pos.ne', div_le_div_iff₀ (mul_pos ha_pos hΦn_pos) (mul_pos hΦn_pos ha_pos)]
      have hmul := mul_le_mul_of_nonneg_right h1 (mul_pos ha_pos hΦn_pos).le
      linarith
    have hstep2 : (K n : ℚ) / (Φ n : ℚ) - (b : ℚ) / (a : ℚ) ≤
        ((b : ℚ) / (a : ℚ)) * (((p : ℚ) + 1) / ((p : ℚ) ^ (e + 1) - 1)) := by
      linarith [hKn_le_Km, hKm_eq]
    have hcomb : 1 / ((a : ℚ) * (Φ n : ℚ)) ≤
        ((b : ℚ) * ((p : ℚ) + 1)) / ((a : ℚ) * ((p : ℚ) ^ (e + 1) - 1)) := by
      rw [← div_mul_div_comm]
      exact le_trans hstep1 hstep2
    rw [div_le_div_iff₀ (mul_pos ha_pos hΦn_pos) (mul_pos ha_pos hpe_pos)] at hcomb
    have hcancel : (a : ℚ) * ((p : ℚ) ^ (e + 1) - 1) ≤ (a : ℚ) * ((b : ℚ) * ((p : ℚ) + 1) * (Φ n : ℚ)) := by
      linarith
    exact le_of_mul_le_mul_left hcancel ha_pos
  have h2adic := (inf_F1_two_adic hp hp2 he2 hu hv hv_odd hS heq).2
  have hexp_le : 2 ^ (n + 1 + padicValNat 2 u) ≤ e + 1 :=
    le_trans (Nat.pow_le_pow_right (by omega) (by omega)) h2adic
  have hp_pow_le : (p : ℚ) ^ (2 ^ (n + 1 + padicValNat 2 u)) ≤ (p : ℚ) ^ (e + 1) :=
    pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hexp_le
  have hbase_simp : (A : ℚ) * (b : ℚ) / c0 =
      (A : ℚ) * (b : ℚ) ^ 2 / ((b - a : ℕ) : ℚ) := by
    rw [hc0_def]
    have hba_pos : (0 : ℚ) < ((b - a : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < b - a)
    field_simp
  have hbp_pos : (0 : ℚ) < (b : ℚ) * ((p : ℚ) + 1) := by positivity
  have hmul_bound := mul_lt_mul_of_pos_left hΦn_bound hbp_pos
  have hcancel : (b : ℚ) * ((p : ℚ) + 1) * ((1 / (b : ℚ)) * ((A : ℚ) * (b : ℚ) / c0) ^ (2 ^ (n - 1))) =
      ((p : ℚ) + 1) * ((A : ℚ) * (b : ℚ) ^ 2 / ((b - a : ℕ) : ℚ)) ^ (2 ^ (n - 1)) := by
    rw [hbase_simp]
    have hbp_cancel : (b : ℚ) * ((p : ℚ) + 1) * (1 / (b : ℚ)) = (p : ℚ) + 1 := by field_simp
    rw [← mul_assoc, hbp_cancel]
  rw [hcancel] at hmul_bound
  have hfinal : (p : ℚ) ^ (2 ^ (n + 1 + padicValNat 2 u)) - 1 <
      ((p : ℚ) + 1) * ((A : ℚ) * (b : ℚ) ^ 2 / ((b - a : ℕ) : ℚ)) ^ (2 ^ (n - 1)) :=
    lt_of_le_of_lt (sub_le_sub_right hp_pow_le 1) (lt_of_le_of_lt hpe_le hmul_bound)
  exact ⟨n, hn_ge1, hn_le_m, hn_spec, hfinal⟩

end InfF1Master

section FourTargets

private lemma pow_base_contradiction {p c r : ℕ} {base B : ℚ}
    (hp3 : 3 ≤ p) (hr : 1 ≤ r) (hbase_nonneg : 0 ≤ base) (hbase_le : base ≤ B)
    (hB_pos : 0 < B) (hstep : B ≤ (p : ℚ) ^ c)
    (hfirst : ((p : ℚ) + 1) * B ≤ (p : ℚ) ^ c - 1)
    (hcontra : (p : ℚ) ^ (c * r) - 1 < ((p : ℚ) + 1) * base ^ r) : False := by
  have hpow_le : base ^ r ≤ B ^ r := pow_le_pow_left₀ hbase_nonneg hbase_le r
  have hB_pow : ((p : ℚ) + 1) * B ^ r ≤ (p : ℚ) ^ (c * r) - 1 := by
    have hr1 : r = 1 + (r - 1) := by omega
    have hsplit_B : B ^ r = B * B ^ (r - 1) := by
      conv_lhs => rw [hr1, pow_add, pow_one]
    have hsplit_p : (p : ℚ) ^ (c * r) = (p : ℚ) ^ c * ((p : ℚ) ^ c) ^ (r - 1) := by
      rw [← pow_succ', ← pow_mul]
      congr 1
      cases r with
      | zero => omega
      | succ k => simp [mul_add]
    have hpow_Br : B ^ (r - 1) ≤ ((p : ℚ) ^ c) ^ (r - 1) :=
      pow_le_pow_left₀ hB_pos.le hstep (r - 1)
    have hpow_ge1 : (1 : ℚ) ≤ ((p : ℚ) ^ c) ^ (r - 1) :=
      one_le_pow₀ (one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p)))
    rw [hsplit_B, hsplit_p]
    have hpc1 : (1 : ℚ) ≤ (p : ℚ) ^ c := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
    have hmul := mul_le_mul hfirst hpow_Br (pow_nonneg hB_pos.le _) (by linarith)
    have hsub : ((p : ℚ) ^ c - 1) * ((p : ℚ) ^ c) ^ (r - 1) ≤
        (p : ℚ) ^ c * ((p : ℚ) ^ c) ^ (r - 1) - 1 := by nlinarith
    linarith
  have h1 : ((p : ℚ) + 1) * base ^ r ≤ ((p : ℚ) + 1) * B ^ r :=
    mul_le_mul_of_nonneg_left hpow_le (by positivity)
  linarith

private lemma prime_not_dvd_sigma_prime_pow {p e : ℕ} (hp : p.Prime) : ¬ p ∣ σ 1 (p ^ e) := by
  have hsig : σ 1 (p ^ e) = ∑ i ∈ Finset.range (e + 1), p ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hp
  rw [hsig, Finset.sum_range_succ']
  simp only [pow_zero]
  intro hdvd
  have hsum_dvd : p ∣ ∑ x ∈ Finset.range e, p ^ (x + 1) :=
    Finset.dvd_sum fun x _ => by rw [pow_succ]; exact dvd_mul_left p _
  exact hp.not_dvd_one ((Nat.dvd_add_right hsum_dvd).1 hdvd)

private lemma prime_not_dvd_prod_S {p : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2) (hpS : p ∉ S) : ¬ p ∣ ∏ s ∈ S, s := by
  intro hdvd
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).1 hdvd
  exact hpS ((Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).1 hps ▸ hs)

private lemma prime_not_dvd_sub_one {p : ℕ} (hp : p.Prime) : ¬ p ∣ (p - 1) := by
  intro hdvd
  have h1 : p - 1 + 1 = p := by have := hp.two_le; omega
  exact hp.not_dvd_one ((Nat.dvd_add_right hdvd).1 (h1 ▸ dvd_refl p))

private lemma prefix_phi_dvd_prod_S {S : Finset ℕ} {k : ℕ}
    (hkl : k ≤ (S.sort (· ≤ ·)).length) :
    (∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1)) ∣ (∏ s ∈ S, (s - 1)) := by
  set L := S.sort (· ≤ ·)
  have hprod_nat : ∏ s ∈ S, (s - 1) = ∏ i ∈ Finset.range L.length, (L[i]! - 1) := by
    have hnodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
    symm
    refine Finset.prod_bij (fun i _ => L[i]!) (fun i hi => by
      have hi' := Finset.mem_range.1 hi
      rw [getElem!_pos L i hi']; exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi'))
      ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj hij
      have hi' := Finset.mem_range.1 hi; have hj' := Finset.mem_range.1 hj
      rw [getElem!_pos L i hi', getElem!_pos L j hj'] at hij
      exact (List.Nodup.getElem_inj_iff hnodup).1 hij
    · intro s hs
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hs)
      exact ⟨i, Finset.mem_range.2 hi, by rw [getElem!_pos L i hi]⟩
  rw [hprod_nat, ← Finset.prod_range_mul_prod_Ico _ hkl]
  exact dvd_mul_right _ _

/-- **Theorem 2, Case 1 (`T = 2`):**
There is no `|F| = 1` solution to `r(p, e) * ∏_{s ∈ S} s / (s - 1) = 2`
for any odd prime `p`, exponent `e ≥ 2`, and nonempty finite set `S` of odd primes. -/
theorem no_inf_F1_target2 {p e : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he2 : 2 ≤ e)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = 2) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heq' : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = ((2 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
    simpa using heq
  have hnondeg : ∀ k, 1 ≤ k → k ≤ (S.sort (· ≤ ·)).length →
      2 * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1) ≠
        1 * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]! := by
    intro k hk1 hkl heqk
    have hL_odd : Odd (∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]!) := by
      apply odd_finset_prod
      intro i hi
      have hi' : i < (S.sort (· ≤ ·)).length := lt_of_lt_of_le (Finset.mem_range.1 hi) hkl
      rw [getElem!_pos (S.sort (· ≤ ·)) i hi']
      have hmem : (S.sort (· ≤ ·))[i] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
      exact (hS _ hmem).1.odd_of_ne_two (hS _ hmem).2
    have hrhs_odd : Odd (1 * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]!) :=
      (odd_one.mul (hp.odd_of_ne_two hp2)).mul hL_odd
    have hlhs_even : Even (2 * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1)) :=
      ⟨(p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1), by ring⟩
    rw [heqk] at hlhs_even
    exact (Nat.not_even_iff_odd.2 hrhs_odd) hlhs_even
  have hv2_2 : padicValNat 2 2 = 1 := padicValNat_self
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · obtain ⟨n, hn1, _, _, hbound⟩ := inf_F1_master (u := 2) (v := 1) (A := 5) (B0 := 4)
      hp hp2 he2 (by norm_num) (by norm_num) (by norm_num)
      hS_ne hS heq' (Or.inr ⟨rfl, rfl⟩) (by norm_num) (by norm_num) hnondeg
    rw [hv2_2] at hbound
    have hexp : 2 ^ (n + 1 + 1) = 8 * 2 ^ (n - 1) := by
      have : n + 1 + 1 = 3 + (n - 1) := by omega
      rw [this, pow_add]; norm_num
    rw [hexp] at hbound
    have h80 : ((5 : ℕ) : ℚ) * ((2 * (3 - 1) : ℕ) : ℚ) ^ 2 / ((2 * (3 - 1) - 1 * 3 : ℕ) : ℚ) = 80 := by
      norm_num
    rw [h80] at hbound
    exact pow_base_contradiction (p := 3) (c := 8) (r := 2 ^ (n - 1)) (B := 80)
      (by omega) (Nat.one_le_pow _ _ (by omega)) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hbound
  · have hp5 : 5 ≤ p := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
    obtain ⟨n, hn1, _, _, hbound⟩ := inf_F1_master (u := 2) (v := 1) (A := 4) (B0 := 8)
      hp hp2 he2 (by norm_num) (by norm_num) (by norm_num)
      hS_ne hS heq' (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hnondeg
    rw [hv2_2] at hbound
    have hexp : 2 ^ (n + 1 + 1) = 8 * 2 ^ (n - 1) := by
      have : n + 1 + 1 = 3 + (n - 1) := by omega
      rw [this, pow_add]; norm_num
    rw [hexp] at hbound
    have hbase_le : (4 : ℚ) * ((2 * (p - 1) : ℕ) : ℚ) ^ 2 / ((2 * (p - 1) - 1 * p : ℕ) : ℚ) ≤
        (p : ℚ) ^ 4 := by
      have hden_pos : (0 : ℚ) < ((2 * (p - 1) - 1 * p : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < 2 * (p - 1) - 1 * p)
      rw [div_le_iff₀ hden_pos]
      have hnat : 4 * (2 * (p - 1)) ^ 2 ≤ p ^ 4 * (2 * (p - 1) - 1 * p) := by
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
        have hsub1 : r + 5 - 1 = r + 4 := by omega
        have hsub2 : 2 * (r + 4) - 1 * (r + 5) = r + 3 := by omega
        rw [hsub1, hsub2]
        have hid : 4 * (2 * (r + 4)) ^ 2 + (r ^ 5 + 23 * r ^ 4 + 210 * r ^ 3 + 934 * r ^ 2 + 1997 * r + 1619) =
            (r + 5) ^ 4 * (r + 3) := by ring
        omega
      exact_mod_cast hnat
    have hfirst : ((p : ℚ) + 1) * (p : ℚ) ^ 4 ≤ (p : ℚ) ^ 8 - 1 := by
      have hnat : (p + 1) * p ^ 4 + 1 ≤ p ^ 8 := by
        obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
        have h1 : r + 5 + 1 + 1 ≤ (r + 5) ^ 4 := by
          have hid : (r + 5 + 1 + 1) + (r ^ 4 + 20 * r ^ 3 + 150 * r ^ 2 + 499 * r + 618) =
              (r + 5) ^ 4 := by ring
          omega
        have h2 : 1 ≤ (r + 5) ^ 4 := Nat.one_le_pow _ _ (by omega)
        have : (r + 5) ^ 8 = (r + 5) ^ 4 * (r + 5) ^ 4 := by ring
        rw [this]; nlinarith
      have hq : ((p : ℚ) + 1) * (p : ℚ) ^ 4 + 1 ≤ (p : ℚ) ^ 8 := by exact_mod_cast hnat
      linarith
    have hstep : (p : ℚ) ^ 4 ≤ (p : ℚ) ^ 8 :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
    exact pow_base_contradiction (p := p) (c := 8) (r := 2 ^ (n - 1)) (B := (p : ℚ) ^ 4)
      (by omega) (Nat.one_le_pow _ _ (by omega)) (by positivity) hbase_le (by positivity)
      hstep hfirst hbound

/-- **Theorem 2, Case 2 (`T = 3`):**
There is no `|F| = 1` solution to `r(p, e) * ∏_{s ∈ S} s / (s - 1) = 3`
for any odd prime `p`, exponent `e ≥ 2`, and nonempty finite set `S` of odd primes with `p ∉ S`. -/
theorem no_inf_F1_target3 {p e : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he2 : 2 ≤ e)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2) (hpS : p ∉ S)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = 3) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have heq' : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = ((3 : ℕ) : ℚ) / ((1 : ℕ) : ℚ) := by
    simpa using heq
  have hnondeg : ∀ k, 1 ≤ k → k ≤ (S.sort (· ≤ ·)).length →
      3 * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1) ≠
        1 * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]! := by
    intro k hk1 hkl heqk
    have hL_odd : Odd (∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]!) := by
      apply odd_finset_prod
      intro i hi
      have hi' : i < (S.sort (· ≤ ·)).length := lt_of_lt_of_le (Finset.mem_range.1 hi) hkl
      rw [getElem!_pos (S.sort (· ≤ ·)) i hi']
      have hmem : (S.sort (· ≤ ·))[i] ∈ S := (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
      exact (hS _ hmem).1.odd_of_ne_two (hS _ hmem).2
    have hrhs_odd : Odd (1 * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]!) :=
      (odd_one.mul (hp.odd_of_ne_two hp2)).mul hL_odd
    have hp_even : Even (p - 1) := by
      obtain ⟨r, hr⟩ := hp.odd_of_ne_two hp2
      exact ⟨r, by omega⟩
    have hlhs_even : Even (3 * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1)) := by
      obtain ⟨r, hr⟩ := hp_even
      exact ⟨3 * r * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1), by rw [hr]; ring⟩
    rw [heqk] at hlhs_even
    exact (Nat.not_even_iff_odd.2 hrhs_odd) hlhs_even
  have hv2_3 : padicValNat 2 3 = 0 := padicValNat_two_of_mod_two (by norm_num)
  set L := S.sort (· ≤ ·) with hL_def
  have hL_len : L.length = S.card := Finset.length_sort _
  have hL_strict : ∀ i j, i < j → j < S.card → L[i]! < L[j]! := by
    intro i j hij hj
    have hi' : i < L.length := by omega
    have hj' : j < L.length := by omega
    rw [getElem!_pos L i hi', getElem!_pos L j hj']
    have hpw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
    have hle := List.pairwise_iff_getElem.1 hpw i j hi' hj' hij
    have hne : L[i] ≠ L[j] := fun h => by
      have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup S (· ≤ ·))).1 h
      omega
    omega
  have hL_mem : ∀ i < S.card, L[i]! ∈ S := by
    intro i hi
    have hi' : i < L.length := by omega
    rw [getElem!_pos L i hi']
    exact (Finset.mem_sort (· ≤ ·)).1 (List.getElem_mem hi')
  rcases eq_or_lt_of_le hp3 with rfl | hp4
  · obtain ⟨n, hn1, hn_le, hcross, hbound⟩ := inf_F1_master (u := 3) (v := 1) (A := 5) (B0 := 4)
      hp hp2 he2 (by norm_num) (by norm_num) (by norm_num)
      hS_ne hS heq' (Or.inr ⟨rfl, rfl⟩) (by norm_num) (by norm_num) hnondeg
    rw [hv2_3] at hbound
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      have h0 : 0 < S.card → 5 ≤ L[0]! := fun h => by
        have hmem := hL_mem 0 h
        have ⟨hps, hs2⟩ := hS _ hmem
        have hs3 : L[0]! ≠ 3 := fun h3 => hpS (h3 ▸ hmem)
        obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2
        have := hps.two_le; omega
      rw [← hL_def] at hcross
      interval_cases n
      · simp only [Finset.range_one, Finset.prod_singleton] at hcross
        have h5 := h0 (by omega)
        have : 3 * (3 - 1) = 6 := rfl
        rw [this, one_mul] at hcross; omega
      · simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton] at hcross
        have h5 := h0 (by omega)
        have h7 : 7 ≤ L[1]! := by
          have hgt := hL_strict 0 1 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 1 (by omega))
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have a0 : 4 * L[0]! ≤ 5 * (L[0]! - 1) := by omega
        have a1 : 6 * L[1]! ≤ 7 * (L[1]! - 1) := by omega
        have amul := Nat.mul_le_mul a0 a1
        have h6 : 3 * (3 - 1) = 6 := rfl
        rw [h6, one_mul] at hcross
        nlinarith
      · simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton] at hcross
        have h5 := h0 (by omega)
        have h7 : 7 ≤ L[1]! := by
          have hgt := hL_strict 0 1 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 1 (by omega))
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have h11 : 11 ≤ L[2]! := by
          have hgt := hL_strict 1 2 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 2 (by omega))
          have h9 : L[2]! ≠ 9 := fun h9 => by rw [h9] at hps; norm_num at hps
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have a0 : 4 * L[0]! ≤ 5 * (L[0]! - 1) := by omega
        have a1 : 6 * L[1]! ≤ 7 * (L[1]! - 1) := by omega
        have a2 : 10 * L[2]! ≤ 11 * (L[2]! - 1) := by omega
        have amul := Nat.mul_le_mul (Nat.mul_le_mul a0 a1) a2
        have h6 : 3 * (3 - 1) = 6 := rfl
        rw [h6, one_mul] at hcross
        have hcross' : 2 * ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) < L[0]! * L[1]! * L[2]! := by
          linarith
        have h1 : 240 * (L[0]! * L[1]! * L[2]!) ≤ 385 * ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) := by
          linarith
        omega
    set r := 2 ^ (n - 1) with hr_def
    have hr8 : 8 ≤ r := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hexp : 2 ^ (n + 1 + 0) = 4 * r := by
      have : n + 1 + 0 = 2 + (n - 1) := by omega
      rw [this, pow_add, ← hr_def]; norm_num
    rw [hexp] at hbound
    have hbase60 : ((5 : ℕ) : ℚ) * ((3 * (3 - 1) : ℕ) : ℚ) ^ 2 / ((3 * (3 - 1) - 1 * 3 : ℕ) : ℚ) = 60 := by
      norm_num
    rw [hbase60] at hbound
    have hpow_gt : (4 : ℚ) * (60 : ℚ) ^ r ≤ (3 : ℚ) ^ (4 * r) - 1 := by
      have h81 : (3 : ℚ) ^ (4 * r) = (81 : ℚ) ^ r := by rw [pow_mul]; norm_num
      rw [h81]
      have hsplit : r = 8 + (r - 8) := by omega
      have h1 : (4 : ℚ) * (60 : ℚ) ^ 8 ≤ (81 : ℚ) ^ 8 - 1 := by norm_num
      have h2 : (60 : ℚ) ^ (r - 8) ≤ (81 : ℚ) ^ (r - 8) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h3 : (1 : ℚ) ≤ (81 : ℚ) ^ (r - 8) := one_le_pow₀ (by norm_num)
      conv_lhs => rw [hsplit, pow_add, ← mul_assoc]
      conv_rhs => rw [hsplit, pow_add]
      have hm := mul_le_mul h1 h2 (by positivity) (by norm_num)
      nlinarith
    push_cast at hbound
    linarith
  · have hp5 : 5 ≤ p := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
    obtain ⟨n, hn1, hn_le, hcross, hbound⟩ := inf_F1_master (u := 3) (v := 1) (A := 4) (B0 := 8)
      hp hp2 he2 (by norm_num) (by norm_num) (by norm_num)
      hS_ne hS heq' (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hnondeg
    rw [hv2_3] at hbound
    have hn4 : 4 ≤ n := by
      by_contra hlt4
      have h0 : 0 < S.card → 3 ≤ L[0]! := fun h => by
        have ⟨hps, hs2⟩ := hS _ (hL_mem 0 h); have := hps.two_le; omega
      have hba12 : 12 * p ≤ 15 * (p - 1) := by omega
      rw [← hL_def] at hcross
      interval_cases n
      · simp only [Finset.range_one, Finset.prod_singleton] at hcross
        have h3 := h0 (by omega)
        have a0 : 2 * L[0]! ≤ 3 * (L[0]! - 1) := by omega
        have h1 : 12 * p * (L[0]! - 1) < 5 * p * L[0]! := by
          have := Nat.mul_le_mul_right (L[0]! - 1) hba12
          linarith
        nlinarith
      · simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton] at hcross
        have h3 := h0 (by omega)
        have h5 : 5 ≤ L[1]! := by
          have hgt := hL_strict 0 1 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 1 (by omega))
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have a0 : 2 * L[0]! ≤ 3 * (L[0]! - 1) := by omega
        have a1 : 4 * L[1]! ≤ 5 * (L[1]! - 1) := by omega
        have amul := Nat.mul_le_mul a0 a1
        have hmul_p : 12 * p * ((L[0]! - 1) * (L[1]! - 1)) < 5 * p * (L[0]! * L[1]!) := by
          have := Nat.mul_le_mul_right ((L[0]! - 1) * (L[1]! - 1)) hba12
          linarith
        have hcancel : 12 * ((L[0]! - 1) * (L[1]! - 1)) < 5 * (L[0]! * L[1]!) := by
          nlinarith
        nlinarith
      · simp only [Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton] at hcross
        have h3 := h0 (by omega)
        have h5 : 5 ≤ L[1]! := by
          have hgt := hL_strict 0 1 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 1 (by omega))
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have h7 : 7 ≤ L[2]! := by
          have hgt := hL_strict 1 2 (by omega) (by omega)
          have ⟨hps, hs2⟩ := hS _ (hL_mem 2 (by omega))
          obtain ⟨k, hk⟩ := hps.odd_of_ne_two hs2; omega
        have a0 : 2 * L[0]! ≤ 3 * (L[0]! - 1) := by omega
        have a1 : 4 * L[1]! ≤ 5 * (L[1]! - 1) := by omega
        have a2 : 6 * L[2]! ≤ 7 * (L[2]! - 1) := by omega
        have amul := Nat.mul_le_mul (Nat.mul_le_mul a0 a1) a2
        have hmul_p : 12 * p * ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) < 5 * p * (L[0]! * L[1]! * L[2]!) := by
          have := Nat.mul_le_mul_right ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) hba12
          linarith
        have hcancel : 12 * ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) < 5 * (L[0]! * L[1]! * L[2]!) := by
          nlinarith
        have h1 : 48 * (L[0]! * L[1]! * L[2]!) ≤ 105 * ((L[0]! - 1) * (L[1]! - 1) * (L[2]! - 1)) := by
          linarith
        omega
    set r := 2 ^ (n - 1) with hr_def
    have hr8 : 8 ≤ r := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hexp : 2 ^ (n + 1 + 0) = 4 * r := by
      have : n + 1 + 0 = 2 + (n - 1) := by omega
      rw [this, pow_add, ← hr_def]; norm_num
    rw [hexp] at hbound
    have hbase_le : (4 : ℚ) * ((3 * (p - 1) : ℕ) : ℚ) ^ 2 / ((3 * (p - 1) - 1 * p : ℕ) : ℚ) ≤
        (p : ℚ) ^ 3 := by
      have hden_pos : (0 : ℚ) < ((3 * (p - 1) - 1 * p : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < 3 * (p - 1) - 1 * p)
      rw [div_le_iff₀ hden_pos]
      have hnat : 4 * (3 * (p - 1)) ^ 2 ≤ p ^ 3 * (3 * (p - 1) - 1 * p) := by
        obtain ⟨k, rfl⟩ : ∃ k, p = k + 5 := ⟨p - 5, by omega⟩
        have hsub1 : k + 5 - 1 = k + 4 := by omega
        have hsub2 : 3 * (k + 4) - 1 * (k + 5) = 2 * k + 7 := by omega
        rw [hsub1, hsub2]
        have hid : 4 * (3 * (k + 4)) ^ 2 + (2 * k ^ 4 + 37 * k ^ 3 + 219 * k ^ 2 + 487 * k + 299) =
            (k + 5) ^ 3 * (2 * k + 7) := by ring
        omega
      exact_mod_cast hnat
    have hpow_le : ((4 : ℚ) * ((3 * (p - 1) : ℕ) : ℚ) ^ 2 / ((3 * (p - 1) - 1 * p : ℕ) : ℚ)) ^ r ≤
        ((p : ℚ) ^ 3) ^ r := pow_le_pow_left₀ (by positivity) hbase_le r
    have hkill : ((p : ℚ) + 1) * ((p : ℚ) ^ 3) ^ r ≤ (p : ℚ) ^ (4 * r) - 1 := by
      rw [← pow_mul]
      have h1 : (p : ℚ) + 1 ≤ (p : ℚ) ^ r - 1 := by
        have hp_le : (p : ℚ) ^ 2 ≤ (p : ℚ) ^ r :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
        have hq : (p : ℚ) + 2 ≤ (p : ℚ) ^ 2 := by
          have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
          nlinarith
        linarith
      have hsplit : (p : ℚ) ^ (4 * r) = (p : ℚ) ^ r * (p : ℚ) ^ (3 * r) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]
      have h3r_ge1 : (1 : ℚ) ≤ (p : ℚ) ^ (3 * r) :=
        one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show (0 : ℚ) ≤ (p : ℚ) + 1 by positivity)
    linarith

/-- **Theorem 2, Case 3 (`T = 100 / 91`):**
There is no `|F| = 1` solution to `r(p, e) * ∏_{s ∈ S} s / (s - 1) = 100 / 91`
for any odd prime `p ≥ 5`, exponent `e ≥ 2`, and nonempty finite set `S` of odd primes with `p ∉ S`. -/
theorem no_inf_F1_target_100_91 {p e : ℕ} {S : Finset ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (he2 : 2 ≤ e)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2) (hpS : p ∉ S)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = ((100 : ℕ) : ℚ) / ((91 : ℕ) : ℚ)) : False := by
  have hp2 : p ≠ 2 := by omega
  have h2adic := (inf_F1_two_adic (u := 100) (v := 91) hp hp2 he2
    (by norm_num) (by norm_num) (by norm_num) hS heq).2
  have hv2_100 : padicValNat 2 100 = 2 := by
    have : 100 = 2 ^ 2 * 25 := by norm_num
    rw [this, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
        padicValNat_two_of_mod_two (by norm_num), add_zero]
  have he15 : 15 ≤ e := by
    have hcard : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
    have h16 : 16 ≤ 2 ^ (S.card + 1 + padicValNat 2 100) := by
      rw [hv2_100]
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (S.card + 1 + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hrat_lt : ratio p e < (100 : ℚ) / 91 := by
    have hprod_gt1 : 1 < ∏ s ∈ S, (s : ℚ) / (s - 1) := by
      obtain ⟨s0, hs0⟩ := hS_ne
      rw [← Finset.mul_prod_erase S _ hs0]
      have hs0_gt : (1 : ℚ) < (s0 : ℚ) / (s0 - 1) := by
        have hs02 : (2 : ℚ) ≤ s0 := by exact_mod_cast (hS s0 hs0).1.two_le
        rw [one_lt_div (by linarith)]; linarith
      have hrest_ge1 : 1 ≤ ∏ s ∈ S.erase s0, (s : ℚ) / (s - 1) := by
        apply Finset.one_le_prod
        intro s hs
        have hs2 : (2 : ℚ) ≤ s := by exact_mod_cast (hS s (Finset.mem_of_mem_erase hs)).1.two_le
        rw [one_le_div (by linarith)]; linarith
      nlinarith
    have hrat_pos : 0 < ratio p e := by linarith [one_lt_ratio hp he2]
    have heq'' : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = (100 : ℚ) / 91 := by simpa using heq
    nlinarith
  have hp13 : 13 ≤ p := by
    by_contra hlt13
    have hp_cases : p = 5 ∨ p = 7 ∨ p = 11 := by
      interval_cases p <;> norm_num at hp <;> simp_all
    rcases hp_cases with rfl | rfl | rfl
    · have h1 := ratio_mono hp (by omega : 2 ≤ e)
      have h2 : ratio 5 2 = 31 / 26 := by rw [ratio_val hp]; norm_num
      linarith
    · have h1 := ratio_mono hp (by omega : 2 ≤ e)
      have h2 : ratio 7 2 = 57 / 50 := by rw [ratio_val hp]; norm_num
      linarith
    · have h1 := ratio_mono hp (by omega : 3 ≤ e)
      have h2 : ratio 11 3 = 1464 / 1332 := by rw [ratio_val hp]; norm_num
      linarith
  have hnat_eq := inf_F1_nat_eq (u := 100) (v := 91) hp (by norm_num) (by norm_num) hS heq
  have hp_ndvd_sig := prime_not_dvd_sigma_prime_pow (e := e) hp
  have hp_ndvd_K := prime_not_dvd_prod_S hp hS hpS
  have hp_ndvd_pm1 := prime_not_dvd_sub_one hp
  have hp_ndvd_100 : ¬ p ∣ 100 := by
    intro hdvd
    have h100 : 100 = 2 ^ 2 * 5 ^ 2 := by norm_num
    rw [h100] at hdvd
    rcases hp.dvd_mul.1 hdvd with h2 | h5
    · have := hp.dvd_of_dvd_pow h2
      have := Nat.le_of_dvd (by norm_num) this; omega
    · have := hp.dvd_of_dvd_pow h5
      have := Nat.le_of_dvd (by norm_num) this; omega
  have hnondeg : ∀ k, 1 ≤ k → k ≤ (S.sort (· ≤ ·)).length →
      100 * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1) ≠
        91 * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]! := by
    intro k hk1 hkl heqk
    set L := S.sort (· ≤ ·)
    have hΦk_dvd := prefix_phi_dvd_prod_S hkl
    rcases eq_or_lt_of_le hp13 with rfl | hp14
    · have h13sq_dvd_rhs : 13 ^ 2 ∣ 91 * 13 * ∏ i ∈ Finset.range k, L[i]! :=
        dvd_mul_of_dvd_left ⟨7, by norm_num⟩ _
      rw [← heqk] at h13sq_dvd_rhs
      have hcop : Nat.Coprime (13 ^ 2) (100 * (13 - 1)) := by decide
      have h13sq_dvd_Φ : 13 ^ 2 ∣ ∏ s ∈ S, (s - 1) :=
        dvd_trans (hcop.dvd_of_dvd_mul_left h13sq_dvd_rhs) hΦk_dvd
      have h13sq_dvd_lhs : 13 ^ 2 ∣ 91 * σ 1 (13 ^ e) * ∏ s ∈ S, s := by
        rw [hnat_eq]; exact dvd_mul_of_dvd_right h13sq_dvd_Φ _
      have h13_dvd : 13 ∣ 7 * (σ 1 (13 ^ e) * ∏ s ∈ S, s) := by
        have hrew : 91 * σ 1 (13 ^ e) * ∏ s ∈ S, s = 13 * (7 * (σ 1 (13 ^ e) * ∏ s ∈ S, s)) := by ring
        rw [hrew, sq] at h13sq_dvd_lhs
        exact (mul_dvd_mul_iff_left (by norm_num)).1 h13sq_dvd_lhs
      have hcop7 : Nat.Coprime 13 7 := by decide
      rcases hp.dvd_mul.1 (hcop7.dvd_of_dvd_mul_left h13_dvd) with h1 | h2
      · exact hp_ndvd_sig h1
      · exact hp_ndvd_K h2
    · have hp_ndvd_91 : ¬ p ∣ 91 := by
        intro hdvd
        have h91 : 91 = 7 * 13 := by norm_num
        rw [h91] at hdvd
        rcases hp.dvd_mul.1 hdvd with h7 | h13
        · have := Nat.le_of_dvd (by norm_num) h7; omega
        · have := Nat.le_of_dvd (by norm_num) h13; omega
      have hp_dvd_rhs : p ∣ 91 * p * ∏ i ∈ Finset.range k, L[i]! :=
        dvd_mul_of_dvd_left (dvd_mul_left p 91) _
      rw [← heqk] at hp_dvd_rhs
      have hp_dvd_Φk : p ∣ ∏ i ∈ Finset.range k, (L[i]! - 1) := by
        rcases hp.dvd_mul.1 hp_dvd_rhs with h1 | h2
        · rcases hp.dvd_mul.1 h1 with h3 | h4
          · exact absurd h3 hp_ndvd_100
          · exact absurd h4 hp_ndvd_pm1
        · exact h2
      have hp_dvd_lhs : p ∣ 91 * σ 1 (p ^ e) * ∏ s ∈ S, s := by
        rw [hnat_eq]; exact dvd_mul_of_dvd_right (dvd_trans hp_dvd_Φk hΦk_dvd) _
      rcases hp.dvd_mul.1 hp_dvd_lhs with h1 | h2
      · rcases hp.dvd_mul.1 h1 with h3 | h4
        · exact hp_ndvd_91 h3
        · exact hp_ndvd_sig h4
      · exact hp_ndvd_K h2
  obtain ⟨n, hn1, _, _, hbound⟩ := inf_F1_master (u := 100) (v := 91) (A := 4) (B0 := 8)
    hp hp2 he2 (by norm_num) (by norm_num) (by norm_num)
    hS_ne hS heq (Or.inl ⟨rfl, rfl⟩) (by omega) (by omega) hnondeg
  rw [hv2_100] at hbound
  have hexp : 2 ^ (n + 1 + 2) = 16 * 2 ^ (n - 1) := by
    have : n + 1 + 2 = 4 + (n - 1) := by omega
    rw [this, pow_add]; norm_num
  rw [hexp] at hbound
  have hbase_le : (4 : ℚ) * ((100 * (p - 1) : ℕ) : ℚ) ^ 2 / ((100 * (p - 1) - 91 * p : ℕ) : ℚ) ≤
      (p : ℚ) ^ 7 := by
    have hden_pos : (0 : ℚ) < ((100 * (p - 1) - 91 * p : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < 100 * (p - 1) - 91 * p)
    rw [div_le_iff₀ hden_pos]
    have hnat : 4 * (100 * (p - 1)) ^ 2 ≤ p ^ 7 * (100 * (p - 1) - 91 * p) := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 13 := ⟨p - 13, by omega⟩
      have hsub1 : r + 13 - 1 = r + 12 := by omega
      have hsub2 : 100 * (r + 12) - 91 * (r + 13) = 9 * r + 17 := by omega
      rw [hsub1, hsub2]
      have h13_5 : 13 ^ 5 ≤ (r + 13) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have hpow : (r + 13) ^ 7 = (r + 13) ^ 5 * (r + 13) ^ 2 := by ring
      rw [hpow]
      have h1 : 40000 ≤ 13 ^ 5 * 17 := by norm_num
      have h2 : (r + 12) ^ 2 ≤ (r + 13) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : 17 ≤ 9 * r + 17 := by omega
      calc 4 * (100 * (r + 12)) ^ 2 = 40000 * (r + 12) ^ 2 := by ring
        _ ≤ (13 ^ 5 * 17) * (r + 13) ^ 2 := Nat.mul_le_mul h1 h2
        _ ≤ ((r + 13) ^ 5 * (9 * r + 17)) * (r + 13) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h13_5 h3)
        _ = (r + 13) ^ 5 * (r + 13) ^ 2 * (9 * r + 17) := by ring
    exact_mod_cast hnat
  have hfirst : ((p : ℚ) + 1) * (p : ℚ) ^ 7 ≤ (p : ℚ) ^ 16 - 1 := by
    have hnat : (p + 1) * p ^ 7 + 1 ≤ p ^ 16 := by
      have hp2_ge : p + 1 ≤ p ^ 2 := by nlinarith
      have h9 : p ^ 9 + 1 ≤ p ^ 16 := by
        have h2 : 2 ≤ p ^ 7 := by
          calc 2 ≤ 13 ^ 7 := by norm_num
            _ ≤ p ^ 7 := Nat.pow_le_pow_left hp13 7
        have hmul : p ^ 9 * 2 ≤ p ^ 16 := by
          calc p ^ 9 * 2 ≤ p ^ 9 * p ^ 7 := Nat.mul_le_mul_left _ h2
            _ = p ^ 16 := by ring
        have : 1 ≤ p ^ 9 := Nat.one_le_pow _ _ hp.pos
        omega
      calc (p + 1) * p ^ 7 + 1 ≤ p ^ 2 * p ^ 7 + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul_right _ hp2_ge) 1
        _ = p ^ 9 + 1 := by ring
        _ ≤ p ^ 16 := h9
    have hq : ((p : ℚ) + 1) * (p : ℚ) ^ 7 + 1 ≤ (p : ℚ) ^ 16 := by exact_mod_cast hnat
    linarith
  have hstep : (p : ℚ) ^ 7 ≤ (p : ℚ) ^ 16 :=
    pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
  exact pow_base_contradiction (p := p) (c := 16) (r := 2 ^ (n - 1)) (B := (p : ℚ) ^ 7)
    (by omega) (Nat.one_le_pow _ _ (by omega)) (by positivity) hbase_le (by positivity)
    hstep hfirst hbound

/-- **Theorem 2, Case 4 (`T = (N + 3) / N`, even-core branch):**
There is no `|F| = 1` solution to `r(p, e) * ∏_{s ∈ S} s / (s - 1) = (N + 3) / N`
for any odd integer `N ≥ 7`, any odd prime `p ≥ 3`, exponent `e ≥ 2`, and nonempty finite set
`S` of odd primes with `p ∉ S`. -/
theorem no_inf_F1_target_even {N p e : ℕ} {S : Finset ℕ}
    (hN7 : 7 ≤ N) (hN_odd : N % 2 = 1)
    (hp : p.Prime) (hp2 : p ≠ 2) (he2 : 2 ≤ e)
    (hS_ne : S.Nonempty) (hS : ∀ s ∈ S, s.Prime ∧ s ≠ 2) (hpS : p ∉ S)
    (heq : ratio p e * ∏ s ∈ S, (s : ℚ) / (s - 1) = ((N + 3 : ℕ) : ℚ) / (N : ℕ)) : False := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2adic := (inf_F1_two_adic (u := N + 3) (v := N) hp hp2 he2
    (by omega) (by omega) hN_odd hS heq).2
  have hv2_N3 : 1 ≤ padicValNat 2 (N + 3) :=
    one_le_padicValNat_of_dvd (by omega) ⟨(N + 3) / 2, by omega⟩
  have he7 : 7 ≤ e := by
    have hcard : 1 ≤ S.card := Finset.Nonempty.card_pos hS_ne
    have h8 : 8 ≤ 2 ^ (S.card + 1 + padicValNat 2 (N + 3)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (S.card + 1 + padicValNat 2 (N + 3)) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hrat_lt : ratio p e < ((N + 3 : ℕ) : ℚ) / (N : ℕ) := by
    have hprod_gt1 : 1 < ∏ s ∈ S, (s : ℚ) / (s - 1) := by
      obtain ⟨s0, hs0⟩ := hS_ne
      rw [← Finset.mul_prod_erase S _ hs0]
      have hs0_gt : (1 : ℚ) < (s0 : ℚ) / (s0 - 1) := by
        have hs02 : (2 : ℚ) ≤ s0 := by exact_mod_cast (hS s0 hs0).1.two_le
        rw [one_lt_div (by linarith)]; linarith
      have hrest_ge1 : 1 ≤ ∏ s ∈ S.erase s0, (s : ℚ) / (s - 1) := by
        apply Finset.one_le_prod
        intro s hs
        have hs2 : (2 : ℚ) ≤ s := by exact_mod_cast (hS s (Finset.mem_of_mem_erase hs)).1.two_le
        rw [one_le_div (by linarith)]; linarith
      nlinarith
    have hrat_pos : 0 < ratio p e := by linarith [one_lt_ratio hp he2]
    nlinarith
  have hp5 : 5 ≤ p := by
    rcases eq_or_lt_of_le hp3 with rfl | hp4
    · exfalso
      have h1 := ratio_mono hp (by omega : 3 ≤ e)
      have h2 : ratio 3 3 = 10 / 7 := by rw [ratio_val hp]; norm_num
      have h3 : ((N + 3 : ℕ) : ℚ) / (N : ℕ) ≤ 10 / 7 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hNq : (7 : ℚ) ≤ N := by exact_mod_cast hN7
        push_cast; linarith
      linarith
    · obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2; omega
  have hN_le : N ≤ 3 * p - 4 := by
    have hrat_gt : 1 + 1 / (p : ℚ) < ratio p e := by
      have h1 := ratio_mono hp (by omega : 3 ≤ e)
      have h3_gt : 1 + 1 / (p : ℚ) < ratio p 3 := by
        rw [ratio_val hp]
        have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
        have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
        rw [one_add_div (by linarith), div_lt_div_iff₀ (by linarith) (mul_pos hp_sub (by positivity))]
        have hdiff : (p : ℚ) * ((p : ℚ) ^ (3 + 1) - 1) - ((p : ℚ) + 1) * (((p : ℚ) - 1) * ((p : ℚ) ^ 3 + 1)) =
            (p : ℚ) ^ 3 - (p : ℚ) ^ 2 - (p : ℚ) + 1 := by ring
        have hpos : (0 : ℚ) < (p : ℚ) ^ 3 - (p : ℚ) ^ 2 - (p : ℚ) + 1 := by nlinarith
        linarith
      linarith
    have hN_lt_3p : N < 3 * p := by
      have hlt : 1 + 1 / (p : ℚ) < ((N + 3 : ℕ) : ℚ) / (N : ℕ) := lt_trans hrat_gt hrat_lt
      have hNq : (0 : ℚ) < N := by positivity
      have hpq : (0 : ℚ) < p := by positivity
      rw [one_add_div hpq.ne', div_lt_div_iff₀ hpq hNq] at hlt
      push_cast at hlt
      have : (N : ℚ) < 3 * (p : ℚ) := by linarith
      exact_mod_cast this
    by_contra hgt
    have hN_eq : N = 3 * p - 2 := by
      obtain ⟨kp, hkp⟩ := hp.odd_of_ne_two hp2
      omega
    have hdiff_id : (p : ℚ) / ((p : ℚ) - 1) - ratio p e =
        ((p : ℚ) + 1) / (((p : ℚ) - 1) * ((p : ℚ) ^ e + 1)) := by
      rw [ratio_val hp]
      have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
      have hp_sub : (p : ℚ) - 1 ≠ 0 := by linarith
      have h1pe : (p : ℚ) ^ e + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hN_diff : 1 / ((N : ℚ) * ((p : ℚ) - 1)) <
        ((p : ℚ) + 1) / (((p : ℚ) - 1) * ((p : ℚ) ^ e + 1)) := by
      have h1 : 1 / ((N : ℚ) * ((p : ℚ) - 1)) =
          (p : ℚ) / ((p : ℚ) - 1) - ((N + 3 : ℕ) : ℚ) / (N : ℕ) := by
        have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
        have hp_sub : (p : ℚ) - 1 ≠ 0 := by linarith
        have hNq : (N : ℚ) ≠ 0 := by positivity
        have hNq_eq : (N : ℚ) = 3 * (p : ℚ) - 2 := by
          have : N + 2 = 3 * p := by omega
          have hq : ((N + 2 : ℕ) : ℚ) = ((3 * p : ℕ) : ℚ) := by exact_mod_cast this
          push_cast at hq; linarith
        field_simp
        push_cast
        linarith
      linarith
    have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
    have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    rw [div_lt_div_iff₀ (mul_pos (by positivity) hp_sub) (mul_pos hp_sub (by positivity))] at hN_diff
    have hpe_lt : (p : ℚ) ^ e + 1 < (N : ℚ) * ((p : ℚ) + 1) := by
      have hcancel : ((p : ℚ) - 1) * ((p : ℚ) ^ e + 1) < ((p : ℚ) - 1) * ((N : ℚ) * ((p : ℚ) + 1)) := by
        linarith
      exact lt_of_mul_lt_mul_left hcancel hp_sub.le
    have hpe_ge : (p : ℚ) ^ 7 ≤ (p : ℚ) ^ e := pow_le_pow_right₀ hp1.le he7
    have hbig : (3 * (p : ℚ)) * ((p : ℚ) + 1) ≤ (p : ℚ) ^ 7 := by
      have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp5
      have hp5_ge : (5 : ℚ) ^ 5 ≤ (p : ℚ) ^ 5 := pow_le_pow_left₀ (by norm_num) hpq 5
      have hsplit : (p : ℚ) ^ 7 = (p : ℚ) ^ 5 * (p : ℚ) ^ 2 := by ring
      rw [hsplit]
      nlinarith
    have hNq_lt : (N : ℚ) < 3 * (p : ℚ) := by exact_mod_cast hN_lt_3p
    nlinarith
  have hnat_eq := inf_F1_nat_eq (u := N + 3) (v := N) hp (by omega) (by omega) hS heq
  have hp_ndvd_sig := prime_not_dvd_sigma_prime_pow (e := e) hp
  have hp_ndvd_K := prime_not_dvd_prod_S hp hS hpS
  have hp_ndvd_pm1 := prime_not_dvd_sub_one hp
  have hnondeg : ∀ k, 1 ≤ k → k ≤ (S.sort (· ≤ ·)).length →
      (N + 3) * (p - 1) * ∏ i ∈ Finset.range k, ((S.sort (· ≤ ·))[i]! - 1) ≠
        N * p * ∏ i ∈ Finset.range k, (S.sort (· ≤ ·))[i]! := by
    intro k hk1 hkl heqk
    set L := S.sort (· ≤ ·)
    have hΦk_dvd := prefix_phi_dvd_prod_S hkl
    by_cases hpN : p ∣ N
    · obtain ⟨t, ht⟩ := hpN
      have ht_pos : 1 ≤ t := by nlinarith
      have ht_lt : t < 3 := by
        have hpt : p * t < p * 3 := by omega
        exact (Nat.mul_lt_mul_left hp.pos).1 hpt
      have ht1 : t = 1 := by
        interval_cases t
        · rfl
        · omega
      have hNp : N = p := by rw [ht, ht1, mul_one]
      have hp_ndvd_p3 : ¬ p ∣ (p + 3) := by
        intro hdvd
        have h3 : p ∣ 3 := (Nat.dvd_add_right (dvd_refl p)).1 hdvd
        have := Nat.le_of_dvd (by norm_num) h3
        omega
      rw [hNp] at heqk hnat_eq
      have hpsq_dvd_rhs : p ^ 2 ∣ p * p * ∏ i ∈ Finset.range k, L[i]! := by
        rw [sq]; exact dvd_mul_right _ _
      rw [← heqk] at hpsq_dvd_rhs
      have hcop : Nat.Coprime (p ^ 2) ((p + 3) * (p - 1)) := by
        apply Nat.Coprime.pow_left
        exact Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.2 hp_ndvd_p3)
          (hp.coprime_iff_not_dvd.2 hp_ndvd_pm1)
      have hpsq_dvd_Φ : p ^ 2 ∣ ∏ s ∈ S, (s - 1) :=
        dvd_trans (hcop.dvd_of_dvd_mul_left hpsq_dvd_rhs) hΦk_dvd
      have hpsq_dvd_lhs : p ^ 2 ∣ p * σ 1 (p ^ e) * ∏ s ∈ S, s := by
        rw [hnat_eq]; exact dvd_mul_of_dvd_right hpsq_dvd_Φ _
      have hp_dvd_prod : p ∣ σ 1 (p ^ e) * ∏ s ∈ S, s := by
        rw [sq, mul_assoc] at hpsq_dvd_lhs
        exact (mul_dvd_mul_iff_left hp.ne_zero).1 hpsq_dvd_lhs
      rcases hp.dvd_mul.1 hp_dvd_prod with h1 | h2
      · exact hp_ndvd_sig h1
      · exact hp_ndvd_K h2
    · have hp_ndvd_lhs : ¬ p ∣ N * σ 1 (p ^ e) * ∏ s ∈ S, s := by
        intro hdvd
        rcases hp.dvd_mul.1 hdvd with h1 | h2
        · rcases hp.dvd_mul.1 h1 with h3 | h4
          · exact hpN h3
          · exact hp_ndvd_sig h4
        · exact hp_ndvd_K h2
      have hp_ndvd_N3 : ¬ p ∣ (N + 3) := by
        intro hdvd
        apply hp_ndvd_lhs
        rw [hnat_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hp_dvd_rhs : p ∣ N * p * ∏ i ∈ Finset.range k, L[i]! :=
        dvd_mul_of_dvd_left (dvd_mul_left p N) _
      rw [← heqk] at hp_dvd_rhs
      have hp_dvd_Φk : p ∣ ∏ i ∈ Finset.range k, (L[i]! - 1) := by
        rcases hp.dvd_mul.1 hp_dvd_rhs with h1 | h2
        · rcases hp.dvd_mul.1 h1 with h3 | h4
          · exact absurd h3 hp_ndvd_N3
          · exact absurd h4 hp_ndvd_pm1
        · exact h2
      apply hp_ndvd_lhs
      rw [hnat_eq]
      exact dvd_mul_of_dvd_right (dvd_trans hp_dvd_Φk hΦk_dvd) _
  have hba : N * p < (N + 3) * (p - 1) := by
    have : N + 4 ≤ 3 * p := by omega
    obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
    have : r + 5 - 1 = r + 4 := by omega
    rw [this]; nlinarith
  have hB0 : 8 ≤ (N + 3) * (p - 1) := by
    have : 4 ≤ p - 1 := by omega
    nlinarith
  obtain ⟨n, hn1, _, _, hbound⟩ := inf_F1_master (u := N + 3) (v := N) (A := 4) (B0 := 8)
    hp hp2 he2 (by omega) (by omega) hN_odd hS_ne hS heq (Or.inl ⟨rfl, rfl⟩) hba hB0 hnondeg
  have hexp_ge : 8 * 2 ^ (n - 1) ≤ 2 ^ (n + 1 + padicValNat 2 (N + 3)) := by
    have h8 : 8 * 2 ^ (n - 1) = 2 ^ (n + 2) := by
      have : n + 2 = 3 + (n - 1) := by omega
      rw [this, pow_add]; norm_num
    rw [h8]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hbound8 : (p : ℚ) ^ (8 * 2 ^ (n - 1)) - 1 <
      ((p : ℚ) + 1) *
        ((4 : ℚ) * (((N + 3) * (p - 1) : ℕ) : ℚ) ^ 2 / (((N + 3) * (p - 1) - N * p : ℕ) : ℚ)) ^
          (2 ^ (n - 1)) := by
    have hple : (p : ℚ) ^ (8 * 2 ^ (n - 1)) ≤ (p : ℚ) ^ (2 ^ (n + 1 + padicValNat 2 (N + 3))) :=
      pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hexp_ge
    linarith
  have hbase_le : (4 : ℚ) * (((N + 3) * (p - 1) : ℕ) : ℚ) ^ 2 /
      (((N + 3) * (p - 1) - N * p : ℕ) : ℚ) ≤ 36 * (p : ℚ) ^ 4 := by
    have hden_ge1 : (1 : ℚ) ≤ (((N + 3) * (p - 1) - N * p : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 1 ≤ (N + 3) * (p - 1) - N * p)
    rw [div_le_iff₀ (by linarith)]
    have hnum_le : 4 * ((N + 3) * (p - 1)) ^ 2 ≤ 36 * p ^ 4 := by
      have hN3 : N + 3 ≤ 3 * p := by omega
      have hpm1 : p - 1 ≤ p := Nat.sub_le p 1
      have hmul : (N + 3) * (p - 1) ≤ 3 * p * p := Nat.mul_le_mul hN3 hpm1
      have hsq : ((N + 3) * (p - 1)) ^ 2 ≤ (3 * p * p) ^ 2 := Nat.pow_le_pow_left hmul 2
      have : 4 * (3 * p * p) ^ 2 = 36 * p ^ 4 := by ring
      omega
    have hnum_q : (4 : ℚ) * (((N + 3) * (p - 1) : ℕ) : ℚ) ^ 2 ≤ 36 * (p : ℚ) ^ 4 := by
      exact_mod_cast hnum_le
    nlinarith
  have hfirst : ((p : ℚ) + 1) * (36 * (p : ℚ) ^ 4) ≤ (p : ℚ) ^ 8 - 1 := by
    have hnat : (p + 1) * (36 * p ^ 4) + 1 ≤ p ^ 8 := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
      have h1 : 36 * (r + 5 + 1) + 1 ≤ (r + 5) ^ 4 := by
        have hid : 36 * (r + 5 + 1) + 1 + (r ^ 4 + 20 * r ^ 3 + 150 * r ^ 2 + 464 * r + 408) =
            (r + 5) ^ 4 := by ring
        omega
      have h2 : 1 ≤ (r + 5) ^ 4 := Nat.one_le_pow _ _ (by omega)
      have hmul := Nat.mul_le_mul_right ((r + 5) ^ 4) h1
      have hsq : (r + 5) ^ 4 * (r + 5) ^ 4 = (r + 5) ^ 8 := by ring
      have hmul2 : (r + 5 + 1) * (36 * (r + 5) ^ 4) + (r + 5) ^ 4 =
          (36 * (r + 5 + 1) + 1) * (r + 5) ^ 4 := by ring
      omega
    have hq : ((p : ℚ) + 1) * (36 * (p : ℚ) ^ 4) + 1 ≤ (p : ℚ) ^ 8 := by exact_mod_cast hnat
    linarith
  have hstep : 36 * (p : ℚ) ^ 4 ≤ (p : ℚ) ^ 8 := by
    have hnat : 36 * p ^ 4 ≤ p ^ 8 := by
      obtain ⟨r, rfl⟩ : ∃ r, p = r + 5 := ⟨p - 5, by omega⟩
      have h36 : 36 ≤ (r + 5) ^ 4 := by
        have hid : 36 + (r ^ 4 + 20 * r ^ 3 + 150 * r ^ 2 + 500 * r + 589) = (r + 5) ^ 4 := by ring
        omega
      calc 36 * (r + 5) ^ 4 ≤ (r + 5) ^ 4 * (r + 5) ^ 4 := Nat.mul_le_mul_right _ h36
        _ = (r + 5) ^ 8 := by ring
    exact_mod_cast hnat
  exact pow_base_contradiction (p := p) (c := 8) (r := 2 ^ (n - 1)) (B := 36 * (p : ℚ) ^ 4)
    (by omega) (Nat.one_le_pow _ _ (by omega)) (by positivity) hbase_le (by positivity)
    hstep hfirst hbound8

end FourTargets

end OeisA63880
