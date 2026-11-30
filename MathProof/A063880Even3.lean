import MathProof.A063880
import Mathlib.Tactic.NormNum.GCD

/-!
# A063880: no even three-prime core `2^a q^b s^c`

Abstract integer lemmas. Throughout, `x = P^e`, `y = R^f`, `sP = σ(P^e)`, `sR = σ(R^f)`, with
`(P-1) sP = P x - 1`, `(R-1) sR = R y - 1`, and the core equation
`N sP sR = (N+3)(1+x)(1+y)` where `N = 2^(a+1) - 1`. Notation in comments:
`δ = 3(P-1) - N`, `α = sP - 1 - x`, `D = (N+3)(1+x) - N sP = 3(P+1) + δα`, `Y = (N+3)(P+1)N`.
-/

namespace OeisA63880

section Even3Abstract

variable {P R x y N sP sR : ℤ}

theorem e3_D_eq (hP : (P - 1) * sP = P * x - 1) :
    (N + 3) * (1 + x) - N * sP = 3 * (P + 1) + (3 * (P - 1) - N) * (sP - 1 - x) := by
  linear_combination (-3 : ℤ) * hP

theorem e3_alpha (hP : (P - 1) * sP = P * x - 1) : (P - 1) * (sP - 1 - x) = x - P := by
  linear_combination hP

theorem e3_beta (hR : (R - 1) * sR = R * y - 1) : (R - 1) * (sR - 1 - y) = y - R := by
  linear_combination hR

theorem e3_DV (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y)) :
    ((N + 3) * (1 + x) - N * sP) * (1 + y) = N * sP * (sR - 1 - y) := by
  linear_combination (-1 : ℤ) * hE

/-- `D > 0`. -/
theorem e3_D_pos (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y))
    (hP2 : 2 ≤ P) (hx : 1 ≤ x) (hR2 : 2 ≤ R) (hy : R < y) (hN : 1 ≤ N) :
    0 < (N + 3) * (1 + x) - N * sP := by
  have hsP : 0 < sP := by nlinarith
  have hβ : 0 < sR - 1 - y := by
    have := e3_beta hR; by_contra h; push_neg at h; nlinarith
  have h := e3_DV hE
  have : 0 < N * sP * (sR - 1 - y) := by positivity
  by_contra hc; push_neg at hc
  nlinarith

/-- `δ ≥ 1` when `e ≥ 3` (i.e. `P^3 ≤ x`), using that `N` and `P` are odd. -/
theorem e3_delta_pos (hP : (P - 1) * sP = P * x - 1) (hD : 0 < (N + 3) * (1 + x) - N * sP)
    (hP5 : 5 ≤ P) (hx : P ^ 3 ≤ x) (hNodd : Odd N) (hPodd : Odd P) :
    1 ≤ 3 * (P - 1) - N := by
  have hDe := e3_D_eq (N := N) hP
  have hα := e3_alpha hP
  have hαge : P ^ 2 + P ≤ sP - 1 - x := by
    by_contra h; push_neg at h
    have : (P - 1) * (sP - 1 - x) < (P - 1) * (P ^ 2 + P) :=
      mul_lt_mul_of_pos_left h (by linarith)
    nlinarith
  by_contra h; push_neg at h
  rcases (by omega : 3 * (P - 1) - N = 0 ∨ 3 * (P - 1) - N ≤ -1) with h0 | h1
  · obtain ⟨k, hk⟩ := hNodd; obtain ⟨m, hm⟩ := hPodd; omega
  · have : (3 * (P - 1) - N) * (sP - 1 - x) ≤ -(sP - 1 - x) := by nlinarith
    nlinarith

/-- `N ≤ 3P - 4` gives `Y = (N+3)(P+1)N ≤ (3P-1)(P+1)(3P-4)`. -/
theorem e3_Y_le (hN : 1 ≤ N) (hδ : 1 ≤ 3 * (P - 1) - N) (hP : 5 ≤ P) :
    (N + 3) * (P + 1) * N ≤ (3 * P - 1) * (P + 1) * (3 * P - 4) := by
  have h1 : N + 3 ≤ 3 * P - 1 := by linarith
  have h2 : N ≤ 3 * P - 4 := by linarith
  have := mul_le_mul h1 h2 (by linarith) (by linarith)
  nlinarith

/-- **Core inequality.** If `D ≤ 2Y` then `α < 2Y`, which is impossible once `e ≥ 6`. -/
theorem e3_contra_of_D_le (hP : (P - 1) * sP = P * x - 1) (hN : 1 ≤ N)
    (hδ : 1 ≤ 3 * (P - 1) - N) (hP5 : 5 ≤ P) (hx : P ^ 6 ≤ x)
    (hDY : (N + 3) * (1 + x) - N * sP ≤ 2 * ((N + 3) * (P + 1) * N)) : False := by
  have hDe := e3_D_eq (N := N) hP
  have hα := e3_alpha hP
  have hY := e3_Y_le hN hδ hP5
  have hα0 : 0 ≤ sP - 1 - x := by nlinarith [pow_le_pow_left₀ (by linarith : (0:ℤ) ≤ 5) hP5 6]
  have hαY : sP - 1 - x ≤ 2 * ((3 * P - 1) * (P + 1) * (3 * P - 4)) := by nlinarith
  have := mul_le_mul_of_nonneg_left hαY (by linarith : (0 : ℤ) ≤ P - 1)
  obtain ⟨t, rfl⟩ : ∃ t, P = t + 5 := ⟨P - 5, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [pow_pos (by linarith : (0:ℤ) < t + 5) 6, mul_nonneg ht ht,
    mul_nonneg (mul_nonneg ht ht) ht, mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht) ht]

/-- **Generic case** (`e ≥ 6`): if `2δ(R²-1) ≤ y - R` there is no solution. -/
theorem e3_generic (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y))
    (hN : 1 ≤ N) (hNodd : Odd N) (hPodd : Odd P) (hP5 : 5 ≤ P) (hx : P ^ 6 ≤ x)
    (hR2 : 2 ≤ R) (hy : R < y) (hcond : 2 * (3 * (P - 1) - N) * (R ^ 2 - 1) ≤ y - R) :
    False := by
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by linarith)) hx
  have hD := e3_D_pos hP hR hE (by linarith) hx1 hR2 hy hN
  have hx3 : P ^ 3 ≤ x := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hx
  have hδ := e3_delta_pos hP hD hP5 hx3 hNodd hPodd
  obtain ⟨-, hs⟩ := even3_sandwich hP hR hE hN (by linarith) (by linarith) hD hy
  have h2 := mul_le_mul_of_nonneg_left hcond hD.le
  have hyR : 0 < y - R := by linarith
  have : ((N + 3) * (1 + x) - N * sP) * (y - R) ≤ 2 * ((N + 3) * (P + 1) * N) * (y - R) := by
    nlinarith
  exact e3_contra_of_D_le hP hN hδ hP5 hx (le_of_mul_le_mul_right this hyR)

/-- `α ≤ 2Y` is impossible for `e ≥ 6`. -/
theorem e3_alpha_contra (hP : (P - 1) * sP = P * x - 1) (hN : 1 ≤ N)
    (hδ : 1 ≤ 3 * (P - 1) - N) (hP5 : 5 ≤ P) (hx : P ^ 6 ≤ x)
    (hαY : sP - 1 - x ≤ 2 * ((N + 3) * (P + 1) * N)) : False := by
  have hα := e3_alpha hP
  have hY := e3_Y_le hN hδ hP5
  have hαY' : sP - 1 - x ≤ 2 * ((3 * P - 1) * (P + 1) * (3 * P - 4)) := by linarith
  have := mul_le_mul_of_nonneg_left hαY' (by linarith : (0 : ℤ) ≤ P - 1)
  obtain ⟨t, rfl⟩ : ∃ t, P = t + 5 := ⟨P - 5, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [pow_pos (by linarith : (0:ℤ) < t + 5) 6, mul_nonneg ht ht,
    mul_nonneg (mul_nonneg ht ht) ht, mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht) ht]

/-- `α ≤ 2Y` with `e = 5` forces `P ≤ 17`. -/
theorem e3_alpha_five (hP : (P - 1) * sP = P * x - 1) (hN : 1 ≤ N)
    (hδ : 1 ≤ 3 * (P - 1) - N) (hP5 : 5 ≤ P) (hx : x = P ^ 5)
    (hαY : sP - 1 - x ≤ 2 * ((N + 3) * (P + 1) * N)) : P ≤ 17 := by
  have hα := e3_alpha hP
  have hY := e3_Y_le hN hδ hP5
  have hαY' : sP - 1 - x ≤ 2 * ((3 * P - 1) * (P + 1) * (3 * P - 4)) := by linarith
  have := mul_le_mul_of_nonneg_left hαY' (by linarith : (0 : ℤ) ≤ P - 1)
  by_contra h; push_neg at h
  subst hx
  obtain ⟨t, rfl⟩ : ∃ t, P = t + 18 := ⟨P - 18, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht]

/-- **Case `f = 3`** (the `w`-trick). Writing `D = R w`, one gets `w ∣ Y`, `α ≤ 2Y`, and the
quadratic `w² - (D + A) w + D² = 0` with `A = N sP`. -/
theorem e3_f_three (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y))
    (hN : 1 ≤ N) (hNodd : Odd N) (hPodd : Odd P) (hP5 : 5 ≤ P) (hx : P ^ 3 ≤ x)
    (hRp : Prime R) (hR5 : 5 ≤ R) (hy : y = R ^ 3) :
    1 ≤ 3 * (P - 1) - N ∧ sP - 1 - x ≤ 2 * ((N + 3) * (P + 1) * N) ∧
    ∃ w, 0 < w ∧ w ∣ (N + 3) * (P + 1) * N ∧ (N + 3) * (1 + x) - N * sP = R * w ∧
      w ^ 2 - ((N + 3) * (1 + x) - N * sP + N * sP) * w +
        ((N + 3) * (1 + x) - N * sP) ^ 2 = 0 := by
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by linarith)) hx
  have hyR : R < y := by
    subst hy
    have : R * 1 < R * (R * R) := mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
    nlinarith
  have hD := e3_D_pos hP hR hE (by linarith) hx1 (by linarith) hyR hN
  have hδ := e3_delta_pos hP hD hP5 hx hNodd hPodd
  obtain ⟨hT, -⟩ := even3_sandwich hP hR hE hN (by linarith) (by linarith) hD hyR
  have key := even3_key_identity hP hR hE
  have hβ := e3_beta hR
  have hDV := e3_DV hE
  have hDe := e3_D_eq (N := N) hP
  subst hy
  generalize hDdef : (N + 3) * (1 + x) - N * sP = D at *
  generalize hδdef : 3 * (P - 1) - N = δ at *
  have hβv : sR - 1 - R ^ 3 = R * (R + 1) := by
    have h1 : (R - 1) * (sR - 1 - R ^ 3 - R * (R + 1)) = 0 := by linear_combination hβ
    have := (mul_eq_zero.1 h1).resolve_left (by intro h; linarith)
    linarith
  rw [hβv] at hDV
  have hDA : D * (R ^ 2 - R + 1) = N * sP * R := by
    have h1 : (R + 1) * (D * (R ^ 2 - R + 1) - N * sP * R) = 0 := by linear_combination hDV
    have := (mul_eq_zero.1 h1).resolve_left (by intro h; linarith)
    linarith
  have hRD : R ∣ D := by
    have : R ∣ D * (R ^ 2 - R + 1) := ⟨N * sP, by rw [hDA]; ring⟩
    rcases hRp.dvd_or_dvd this with h | h
    · exact h
    · exfalso
      have h1 : R ∣ 1 := by
        have : R ∣ R ^ 2 - R + 1 - R * (R - 1) := dvd_sub h (dvd_mul_right R _)
        simpa [show R ^ 2 - R + 1 - R * (R - 1) = 1 by ring] using this
      have := Int.le_of_dvd one_pos h1
      linarith
  obtain ⟨w, hw⟩ := hRD
  have hw0 : 0 < w := by
    by_contra h; push_neg at h; nlinarith
  -- divide the key identity by `R (R² - 1)`
  have hcan : (-(δ * R - (N + 3) * (P - 1))) * R * w = (N + 3) * (P + 1) * N + δ * w := by
    have hne : R * (R ^ 2 - 1) ≠ 0 := mul_ne_zero (by linarith) (by nlinarith)
    apply mul_right_cancel₀ hne
    rw [hw] at key
    linear_combination key
  generalize hTdef : -(δ * R - (N + 3) * (P - 1)) = T at hT hcan
  have hYpos : 0 < (N + 3) * (P + 1) * N := by positivity
  have hfac : w * (T * R - δ) = (N + 3) * (P + 1) * N := by linear_combination hcan
  have hk : 1 ≤ T * R - δ := by
    by_contra h; push_neg at h
    have : w * (T * R - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0.le (by linarith)
    linarith
  have hwY : w ≤ (N + 3) * (P + 1) * N := by nlinarith
  refine ⟨hδ, ?_, w, hw0, ⟨T * R - δ, hfac.symm⟩, hw, ?_⟩
  · have hα0 : 0 ≤ sP - 1 - x := by
      have hαe := e3_alpha hP
      have : P ^ 3 ≥ P := le_self_pow₀ (by linarith) (by norm_num)
      by_contra h; push_neg at h
      have := mul_neg_of_pos_of_neg (show (0:ℤ) < P - 1 by linarith) h
      linarith
    have hRw : 0 < R * w := mul_pos (by linarith) hw0
    have h1 : R * w ≤ T * (R * w) := le_mul_of_one_le_left hRw.le hT
    have hDle : D ≤ (N + 3) * (P + 1) * N + δ * w := by
      rw [hw]; linarith [show T * (R * w) = T * R * w by ring]
    have hδw : δ * w ≤ δ * ((N + 3) * (P + 1) * N) :=
      mul_le_mul_of_nonneg_left hwY (by linarith)
    have hYδ : (N + 3) * (P + 1) * N ≤ δ * ((N + 3) * (P + 1) * N) :=
      le_mul_of_one_le_left hYpos.le hδ
    have h2 : δ * (sP - 1 - x) ≤ δ * (2 * ((N + 3) * (P + 1) * N)) := by
      have : 3 * (P + 1) > 0 := by linarith
      linarith
    exact le_of_mul_le_mul_left h2 (by linarith)
  · have h1 : w * (R ^ 2 - R + 1) = N * sP := by
      apply mul_left_cancel₀ (show R ≠ 0 by intro h; linarith)
      linear_combination hDA - (R ^ 2 - R + 1) * hw
    rw [hw]
    linear_combination w * h1

/-- **Covering lemma.** `1 + R^f ≤ N σ(P^e) (R + 1)`. -/
theorem e3_cover (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y)) (hy : 0 ≤ y) (hA : 0 < N * sP)
    (hR1 : 0 ≤ R) : 1 + y ≤ N * sP * (R + 1) := by
  have hDV := e3_DV hE
  have hβ := e3_beta hR
  have h : (1 + y) * (N * sP - (R - 1) * ((N + 3) * (1 + x) - N * sP)) = N * sP * (R + 1) := by
    linear_combination (-(R - 1)) * hDV - (N * sP) * hβ
  have hpos : 0 < N * sP * (R + 1) := mul_pos hA (by linarith)
  have hc : 1 ≤ N * sP - (R - 1) * ((N + 3) * (1 + x) - N * sP) := by
    by_contra hc; push_neg at hc
    have : (1 + y) * (N * sP - (R - 1) * ((N + 3) * (1 + x) - N * sP)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  calc 1 + y = (1 + y) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by linarith)
    _ = _ := h

/-- **Case `f = 2`, `e ≥ 7`.** No solution. -/
theorem e3_f_two (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y))
    (hN : 1 ≤ N) (hNodd : Odd N) (hPodd : Odd P) (hP5 : 5 ≤ P) (hx : P ^ 7 ≤ x)
    (hR2 : 2 ≤ R) (hy : y = R ^ 2) : False := by
  have hx1 : 1 ≤ x := le_trans (one_le_pow₀ (by linarith)) hx
  have hyR : R < y := by subst hy; nlinarith
  have hD := e3_D_pos hP hR hE (by linarith) hx1 hR2 hyR hN
  have hx3 : P ^ 3 ≤ x := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hx
  have hδ := e3_delta_pos hP hD hP5 hx3 hNodd hPodd
  obtain ⟨hT, -⟩ := even3_sandwich hP hR hE hN (by linarith) (by linarith) hD hyR
  have key := even3_key_identity hP hR hE
  have hα := e3_alpha hP
  have hDe := e3_D_eq (N := N) hP
  have hY := e3_Y_le hN hδ hP5
  have hα6 : P ^ 6 ≤ sP - 1 - x := by
    by_contra h; push_neg at h
    have h1 := mul_lt_mul_of_pos_left h (show (0:ℤ) < P - 1 by linarith)
    have : P ^ 7 = P ^ 6 * P := by ring
    have : P ≤ P ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
    nlinarith
  have h10 : 10 * ((N + 3) * (P + 1) * N) < P ^ 6 := by
    have : 10 * ((N + 3) * (P + 1) * N) ≤ 10 * ((3 * P - 1) * (P + 1) * (3 * P - 4)) := by
      linarith
    obtain ⟨t, rfl⟩ : ∃ t, P = t + 5 := ⟨P - 5, by ring⟩
    have ht : 0 ≤ t := by linarith
    nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht,
      mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht) ht) ht]
  subst hy
  generalize hDdef : (N + 3) * (1 + x) - N * sP = D at *
  generalize hδdef : 3 * (P - 1) - N = δ at *
  generalize hTdef : -(δ * R - (N + 3) * (P - 1)) = T at *
  generalize hYdef : (N + 3) * (P + 1) * N = Y at *
  generalize hαdef : sP - 1 - x = α at *
  have hYpos : 0 < Y := by rw [← hYdef]; positivity
  have hcan : T * D * R = Y * R + δ * D * (R + 1) := by
    apply mul_right_cancel₀ (show R - 1 ≠ 0 by intro h; linarith)
    linear_combination key
  have hk : D * ((T - δ) * R - δ) = Y * R := by linear_combination hcan
  have hRpos : (0 : ℤ) < R := by linarith
  have hk1 : 1 ≤ (T - δ) * R - δ := by
    by_contra h; push_neg at h
    have : D * ((T - δ) * R - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le (by linarith)
    have := mul_pos hYpos hRpos
    linarith
  have hDle : D ≤ Y * R := by
    have := mul_le_mul_of_nonneg_left hk1 hD.le; linarith
  have hα0 : 0 ≤ α := le_trans (by positivity) hα6
  have hDα : δ * α ≤ D := by linarith
  have hαD : α ≤ D := le_trans (le_mul_of_one_le_left hα0 hδ) hDα
  have h10R : 10 * ((T - δ) * R - δ) < R := by
    have h1 : 10 * Y * R < D * R := mul_lt_mul_of_pos_right (by linarith) hRpos
    have h2 : D * (10 * ((T - δ) * R - δ)) < D * R := by linarith
    exact lt_of_mul_lt_mul_left h2 hD.le
  have hTδ : 1 ≤ T - δ := by
    by_contra h; push_neg at h
    have : (T - δ) * R ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hRpos.le
    linarith
  have hRle : R ≤ (T - δ) * R := le_mul_of_one_le_left hRpos.le hTδ
  have h9 : 9 * R < 10 * δ := by linarith
  have h3 : 9 * (δ * α) ≤ 9 * (Y * R) := by linarith
  have h4 : 9 * (Y * R) < 10 * δ * Y := by
    have := mul_lt_mul_of_pos_left h9 hYpos; linarith
  have h5 : δ * (9 * α) < δ * (10 * Y) := by linarith
  have h6 := lt_of_mul_lt_mul_left h5 (by linarith)
  linarith

/-- A quadratic with no root in `[0, g]`. -/
theorem e3_quad_no_root {w g S C : ℤ} (hw0 : 0 ≤ w) (hwg : w ≤ g) (h2g : 2 * g ≤ S)
    (hfg : 0 < g ^ 2 - S * g + C) (hf : w ^ 2 - S * w + C = 0) : False := by
  have : 0 ≤ (g - w) * (S - w - g) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Generic-case side condition: `2δ(s²-1) ≤ s^c - s` once `c ≥ 4` and `q ≤ s`. -/
theorem e3_cond {q s N y : ℤ} (hN : 1 ≤ N) (hqs : q ≤ s) (hs : 6 ≤ s) (hy : s ^ 4 ≤ y) :
    2 * (3 * (q - 1) - N) * (s ^ 2 - 1) ≤ y - s := by
  have h1 : 2 * (3 * (q - 1) - N) * (s ^ 2 - 1) ≤ 6 * s * (s ^ 2 - 1) := by
    have : 0 ≤ s ^ 2 - 1 := by nlinarith
    nlinarith
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 6 := ⟨s - 6, by ring⟩
  have ht : 0 ≤ t := by linarith
  nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht,
    mul_nonneg (mul_nonneg (mul_nonneg ht ht) ht) ht]

/-- Covering contradiction: `1 + y ≤ N σ (s+1)`, `N ≤ 3s - 4`, `4σ ≤ 5z`, `z ≤ s^k`,
`s^(k+3) ≤ y` is impossible for `s ≥ 6`. -/
theorem e3_cover_contra {s N σ z y : ℤ} {k : ℕ} (hs : 6 ≤ s) (hN : 1 ≤ N) (hNs : N ≤ 3 * s - 4)
    (hσ : 4 * σ ≤ 5 * z) (hz0 : 0 ≤ z) (hz : z ≤ s ^ k) (hy : s ^ (k + 3) ≤ y)
    (hcov : 1 + y ≤ N * σ * (s + 1)) : False := by
  have hsk : 0 < s ^ k := by positivity
  have hσ0 : 0 ≤ σ := by
    by_contra h; push_neg at h
    have : N * σ * (s + 1) < 0 := by
      have := mul_neg_of_pos_of_neg (show (0:ℤ) < N by linarith) h
      exact mul_neg_of_neg_of_pos this (by linarith)
    have : 0 ≤ y := le_trans (by positivity) hy
    linarith
  have h1 : 4 * (N * σ * (s + 1)) ≤ (3 * s - 4) * (5 * s ^ k) * (s + 1) := by
    have a1 : N * σ ≤ (3 * s - 4) * σ := mul_le_mul_of_nonneg_right hNs hσ0
    have a2 : 4 * σ ≤ 5 * s ^ k := by linarith
    have a3 : (3 * s - 4) * (4 * σ) ≤ (3 * s - 4) * (5 * s ^ k) :=
      mul_le_mul_of_nonneg_left a2 (by linarith)
    nlinarith
  have h2 : s ^ (k + 3) = s ^ k * s ^ 3 := by ring
  rw [h2] at hy
  have h3 : (3 * s - 4) * (5 * s ^ k) * (s + 1) < 4 * (s ^ k * s ^ 3) := by
    have : (3 * s - 4) * 5 * (s + 1) < 4 * s ^ 3 := by
      obtain ⟨t, rfl⟩ : ∃ t, s = t + 6 := ⟨s - 6, by ring⟩
      have ht : 0 ≤ t := by linarith
      nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]
    nlinarith
  linarith

/-- `4 σ(P^e) ≤ 5 P^e` for `P ≥ 5`. -/
theorem e3_sigma_le {P x sP : ℤ} (hP : (P - 1) * sP = P * x - 1) (hP5 : 5 ≤ P) (hx : 0 ≤ x) :
    4 * sP ≤ 5 * x := by
  by_contra h; push_neg at h
  have := mul_lt_mul_of_pos_left h (show (0:ℤ) < P - 1 by linarith)
  nlinarith

end Even3Abstract

section Even3Finite

/-- **Finite check** (`e = 5`, `5 ≤ P ≤ 17`). -/
theorem e3_finite {P a : ℕ} {N x sP R w : ℤ} (hPp : P.Prime) (hP5 : 5 ≤ P) (hP17 : P ≤ 17)
    (ha2 : 2 ≤ a)
    (hNa : N = 2 ^ (a + 1) - 1) (hx : x = (P : ℤ) ^ 5)
    (hsP : ((P : ℤ) - 1) * sP = P * x - 1) (hδ : 1 ≤ 3 * ((P : ℤ) - 1) - N)
    (hw0 : 0 < w) (hwY : w ∣ (N + 3) * ((P : ℤ) + 1) * N)
    (hD : (N + 3) * (1 + x) - N * sP = R * w)
    (hq : w ^ 2 - ((N + 3) * (1 + x) - N * sP + N * sP) * w +
      ((N + 3) * (1 + x) - N * sP) ^ 2 = 0) : False := by
  subst hx
  have hsP' : sP = 1 + P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5 := by
    have h1 : ((P : ℤ) - 1) * (sP - (1 + P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5)) = 0 := by
      linear_combination hsP
    have h5 : (5 : ℤ) ≤ P := by exact_mod_cast hP5
    have := (mul_eq_zero.1 h1).resolve_left (by intro h; linarith)
    linarith
  subst hsP'
  have ha : a ≤ 4 := by
    by_contra h; push_neg at h
    have : (2 : ℤ) ^ 6 ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (P : ℤ) ≤ 17 := by exact_mod_cast hP17
    omega
  have hwD : w ∣ (N + 3) * (1 + (P : ℤ) ^ 5) - N * (1 + P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5) :=
    ⟨R, by rw [hD]; ring⟩
  have hY0 : (N + 3) * ((P : ℤ) + 1) * N ≠ 0 := by
    have h2 : (2 : ℤ) ^ 1 ≤ 2 ^ (a + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hP1 : (1 : ℤ) ≤ P := by exact_mod_cast (by omega : 1 ≤ P)
    have hN1 : 1 ≤ N := by rw [hNa]; linarith
    exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  have hwg := Int.dvd_coe_gcd hwD hwY
  have hg0 : 0 < ((Int.gcd ((N + 3) * (1 + (P : ℤ) ^ 5) -
      N * (1 + P + P ^ 2 + P ^ 3 + P ^ 4 + P ^ 5)) ((N + 3) * ((P : ℤ) + 1) * N) : ℕ) : ℤ) := by
    exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hY0
  have hwle := Int.le_of_dvd hg0 hwg
  refine e3_quad_no_root hw0.le hwle ?_ ?_ hq <;> subst hNa <;>
    interval_cases P <;> (try norm_num at hPp) <;> interval_cases a <;> (try norm_num at hδ) <;> norm_num

end Even3Finite


end OeisA63880

namespace OeisA63880

section Even3Shape

theorem v2_facts {e k : ℕ} (hk : padicValNat 2 (e + 1) = k) :
    2 ^ k ∣ e + 1 ∧ ¬ 2 ^ (k + 1) ∣ e + 1 := by
  have h0 : e + 1 ≠ 0 := by omega
  refine ⟨(padicValNat_dvd_iff_le h0).2 hk.ge, fun h => ?_⟩
  have := (padicValNat_dvd_iff_le h0).1 h
  omega

/-- **Exponent shapes** for an even core `2^a q^b s^c` (from the 2-adic identity). -/
theorem even3_shape {n q s : ℕ} (h : A n) (hS : n.primeFactors = {2, q, s})
    (hq2 : q ≠ 2) (hs2 : s ≠ 2) (hqs : q ≠ s) :
    (n.factorization q % 4 = 1 ∧ n.factorization s % 8 = 3) ∨
    (n.factorization q % 8 = 3 ∧ n.factorization s % 4 = 1) ∨
    (n.factorization q % 16 = 7 ∧ n.factorization s % 2 = 0) ∨
    (n.factorization q % 2 = 0 ∧ n.factorization s % 16 = 7) := by
  have H := two_adic_identity h
  rw [hS] at H
  have h2q : (2 : ℕ) ∉ ({q, s} : Finset ℕ) := by simp [Ne.symm hq2, Ne.symm hs2]
  have hqs' : q ∉ ({s} : Finset ℕ) := by simp [hqs]
  rw [Finset.sum_filter, Finset.card_filter, Finset.sum_insert h2q, Finset.sum_insert hqs',
    Finset.sum_singleton, Finset.sum_insert h2q, Finset.sum_insert hqs',
    Finset.sum_singleton] at H
  generalize hb : n.factorization q = b at H ⊢
  generalize hc : n.factorization s = c at H ⊢
  generalize hvb : padicValNat 2 (b + 1) = vb at H
  generalize hvc : padicValNat 2 (c + 1) = vc at H
  obtain ⟨hb1, hb2⟩ := v2_facts hvb
  obtain ⟨hc1, hc2⟩ := v2_facts hvc
  rcases Nat.even_or_odd b with hbe | hbo <;> rcases Nat.even_or_odd c with hce | hco
  · have : ¬ Odd b := Nat.not_odd_iff_even.2 hbe
    have : ¬ Odd c := Nat.not_odd_iff_even.2 hce
    simp [hq2, hs2, *] at H
  · have : ¬ Odd b := Nat.not_odd_iff_even.2 hbe
    have : ¬ Even c := Nat.not_even_iff_odd.2 hco
    simp [hq2, hs2, *] at H
    have hv : vc = 3 := by omega
    subst hv
    obtain ⟨k, rfl⟩ := hbe
    right; right; right
    norm_num at hc1 hc2
    omega
  · have : ¬ Even b := Nat.not_even_iff_odd.2 hbo
    have : ¬ Odd c := Nat.not_odd_iff_even.2 hce
    simp [hq2, hs2, *] at H
    have hv : vb = 3 := by omega
    subst hv
    obtain ⟨k, rfl⟩ := hce
    right; right; left
    norm_num at hb1 hb2
    omega
  · have : ¬ Even b := Nat.not_even_iff_odd.2 hbo
    have : ¬ Even c := Nat.not_even_iff_odd.2 hco
    simp [hq2, hs2, *] at H
    obtain ⟨k, rfl⟩ := hbo
    obtain ⟨m, rfl⟩ := hco
    have hvb1 : 1 ≤ vb := by
      by_contra h0; push_neg at h0; interval_cases vb; norm_num at hb2
    have hvc1 : 1 ≤ vc := by
      by_contra h0; push_neg at h0; interval_cases vc; norm_num at hc2
    rcases (by omega : (vb = 1 ∧ vc = 2) ∨ (vb = 2 ∧ vc = 1)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · left; norm_num at hb1 hb2 hc1 hc2; omega
    · right; left; norm_num at hb1 hb2 hc1 hc2; omega

end Even3Shape


section Even3Main

open scoped ArithmeticFunction.sigma

theorem int_odd_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : Odd (p : ℤ) := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  exact ⟨k, by exact_mod_cast hk⟩

/-- **No even three-prime core** `2^a q^b s^c` with `5 ≤ q < s` (equation form). -/
theorem even3_eq_false {q s a b c : ℕ} (hq : q.Prime) (hs : s.Prime) (hq5 : 5 ≤ q)
    (hqs : q < s) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hshape : (b % 4 = 1 ∧ c % 8 = 3) ∨ (b % 8 = 3 ∧ c % 4 = 1) ∨
      (b % 16 = 7 ∧ c % 2 = 0) ∨ (b % 2 = 0 ∧ c % 16 = 7))
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (s ^ c) = 2 * ((1 + 2 ^ a) * (1 + q ^ b) * (1 + s ^ c))) :
    False := by
  have h2 := sigma_prime_pow_int Nat.prime_two a
  have hPq := sigma_prime_pow_int hq b
  have hPs := sigma_prime_pow_int hs c
  have hE0 : ((σ 1 (2 ^ a) * σ 1 (q ^ b) * σ 1 (s ^ c) : ℕ) : ℤ) =
      ((2 * ((1 + 2 ^ a) * (1 + q ^ b) * (1 + s ^ c)) : ℕ) : ℤ) := by rw [h]
  push_cast at hE0 h2
  generalize hσ2 : (σ 1 (2 ^ a) : ℤ) = S2 at hE0 h2
  generalize hσq : (σ 1 (q ^ b) : ℤ) = sq at hE0 hPq
  generalize hσs : (σ 1 (s ^ c) : ℤ) = ss at hE0 hPs
  set N : ℤ := 2 ^ (a + 1) - 1 with hN
  have hS2 : S2 = N := by rw [hN, pow_succ]; linarith
  have hE : N * sq * ss = (N + 3) * (1 + (q : ℤ) ^ b) * (1 + (s : ℤ) ^ c) := by
    rw [← hS2, hE0]; rw [hS2, hN, pow_succ]; ring
  have hE' : N * ss * sq = (N + 3) * (1 + (s : ℤ) ^ c) * (1 + (q : ℤ) ^ b) := by
    linear_combination hE
  have h2a : (2 : ℤ) ^ 2 ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  have hN1 : 1 ≤ N := by rw [hN, pow_succ]; linarith
  have hNodd : Odd N := ⟨2 ^ a - 1, by rw [hN, pow_succ]; ring⟩
  have hq2 : q ≠ 2 := by omega
  have hs2 : s ≠ 2 := by omega
  have hqo := int_odd_of_prime hq hq2
  have hso := int_odd_of_prime hs hs2
  have hq5z : (5 : ℤ) ≤ q := by exact_mod_cast hq5
  have hqsz : (q : ℤ) < s := by exact_mod_cast hqs
  have hs5z : (5 : ℤ) ≤ s := by linarith
  have hs6z : (6 : ℤ) ≤ s := by exact_mod_cast (by omega : 6 ≤ s)
  have hqP : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hsP : Prime (s : ℤ) := Nat.prime_iff_prime_int.mp hs
  have powq : ∀ k, k ≤ b → (q : ℤ) ^ k ≤ (q : ℤ) ^ b := fun k hk =>
    pow_le_pow_right₀ (by linarith) hk
  have pows : ∀ k, k ≤ c → (s : ℤ) ^ k ≤ (s : ℤ) ^ c := fun k hk =>
    pow_le_pow_right₀ (by linarith) hk
  have hqb : (q : ℤ) < (q : ℤ) ^ b := by
    have := powq 2 hb; nlinarith
  have hsc : (s : ℤ) < (s : ℤ) ^ c := by
    have := pows 2 hc; nlinarith
  -- generic case with `P = q`, `R = s`
  have generic : 6 ≤ b → 4 ≤ c → False := fun hb6 hc4 =>
    e3_generic hPq hPs hE hN1 hNodd hqo hq5z (powq 6 hb6) (by linarith) hsc
      (e3_cond hN1 hqsz.le hs6z (pows 4 hc4))
  -- `δ_s ≥ 1` when `c ≥ 3`
  have deltas : 3 ≤ c → N ≤ 3 * s - 4 := fun hc3 => by
    have hD := e3_D_pos hPs hPq hE' (by linarith) (by linarith [pows 0 (by omega)])
      (by linarith) hqb hN1
    have := e3_delta_pos hPs hD hs5z (pows 3 hc3) hNodd hso
    linarith
  -- covering contradiction with `P = q`, `R = s`
  have cover : ∀ k : ℕ, 3 ≤ c → (q : ℤ) ^ b ≤ (s : ℤ) ^ k → k + 3 ≤ c → False := by
    intro k hc3 hz hkc
    have hsq0 : 0 < N * sq := by
      have : 0 < sq := by nlinarith
      positivity
    have hcov := e3_cover hPs hE (by linarith [pows 0 (by omega)]) hsq0 (by linarith)
    exact e3_cover_contra (k := k) hs6z hN1 (deltas hc3) (e3_sigma_le hPq hq5z (by linarith))
      (by linarith) hz (pows (k + 3) hkc) hcov
  rcases hshape with ⟨hb4, hc8⟩ | ⟨hb8, hc4⟩ | ⟨hb16, hc2⟩ | ⟨hb2, hc16⟩
  · rcases (by omega : c = 3 ∨ 11 ≤ c) with rfl | hc11
    · obtain ⟨hδ, hαY, w, hw0, hwY, hD, hquad⟩ :=
        e3_f_three hPq hPs hE hN1 hNodd hqo hq5z (powq 3 (by omega)) hsP hs5z rfl
      rcases (by omega : b = 5 ∨ 9 ≤ b) with rfl | hb9
      · have h17 := e3_alpha_five hPq hN1 hδ hq5z rfl hαY
        exact e3_finite hq hq5 (by exact_mod_cast h17) ha rfl rfl hPq hδ hw0 hwY hD hquad
      · exact e3_alpha_contra hPq hN1 hδ hq5z (powq 6 (by omega)) hαY
    · rcases (by omega : b = 5 ∨ 9 ≤ b) with rfl | hb9
      · exact cover 5 (by omega) (pow_le_pow_left₀ (by linarith) hqsz.le 5) (by omega)
      · exact generic (by omega) (by omega)
  · rcases (by omega : b = 3 ∨ 11 ≤ b) with rfl | hb11
    · obtain ⟨hδ, hαY, w, hw0, hwY, hD, hquad⟩ :=
        e3_f_three hPs hPq hE' hN1 hNodd hso hs5z (pows 3 (by omega)) hqP hq5z rfl
      rcases (by omega : c = 5 ∨ 9 ≤ c) with rfl | hc9
      · have h17 := e3_alpha_five hPs hN1 hδ hs5z rfl hαY
        exact e3_finite hs (by omega) (by exact_mod_cast h17) ha rfl rfl hPs hδ hw0 hwY hD hquad
      · exact e3_alpha_contra hPs hN1 hδ hs5z (pows 6 (by omega)) hαY
    · exact generic (by omega) (by omega)
  · rcases (by omega : c = 2 ∨ 4 ≤ c) with rfl | hc4
    · exact e3_f_two hPq hPs hE hN1 hNodd hqo hq5z (powq 7 (by omega)) (by linarith) rfl
    · exact generic (by omega) hc4
  · rcases (by omega : b ≤ 4 ∨ 6 ≤ b) with hb4 | hb6
    · have hz : (q : ℤ) ^ b ≤ (s : ℤ) ^ 4 :=
        le_trans (pow_le_pow_right₀ (by linarith) hb4) (pow_le_pow_left₀ (by linarith) hqsz.le 4)
      exact cover 4 (by omega) hz (by omega)
    · exact generic hb6 (by omega)

/-- Equation form of membership for a core with prime factors `{2, q, s}`. -/
theorem even3_equation {n q s : ℕ} (h : A n) (hS : n.primeFactors = {2, q, s})
    (hq2 : q ≠ 2) (hs2 : s ≠ 2) (hqs : q ≠ s) :
    σ 1 (2 ^ n.factorization 2) * σ 1 (q ^ n.factorization q) * σ 1 (s ^ n.factorization s) =
      2 * ((1 + 2 ^ n.factorization 2) * (1 + q ^ n.factorization q) *
        (1 + s ^ n.factorization s)) := by
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization, hS] at hprod
  have h2q : (2 : ℕ) ∉ ({q, s} : Finset ℕ) := by simp [Ne.symm hq2, Ne.symm hs2]
  have hqs' : q ∉ ({s} : Finset ℕ) := by simp [hqs]
  rw [Finset.prod_insert h2q, Finset.prod_insert hqs', Finset.prod_singleton,
    Finset.prod_insert h2q, Finset.prod_insert hqs', Finset.prod_singleton] at hprod
  rw [mul_assoc, hprod]; ring

/-- Ordered version: `5 ≤ q < s`. -/
theorem not_core_even_three_prime_lt {n q s : ℕ} (h : A n) (hS : n.primeFactors = {2, q, s})
    (hq5 : 5 ≤ q) (hqs : q < s) (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) :
    False := by
  have mem : ∀ p ∈ ({2, q, s} : Finset ℕ), p ∈ n.primeFactors := fun p hp => hS ▸ hp
  have hq := Nat.prime_of_mem_primeFactors (mem q (by simp))
  have hs := Nat.prime_of_mem_primeFactors (mem s (by simp))
  have hq2 : q ≠ 2 := by omega
  have hs2 : s ≠ 2 := by omega
  exact even3_eq_false hq hs hq5 hqs (hpow 2 (mem 2 (by simp))) (hpow q (mem q (by simp)))
    (hpow s (mem s (by simp))) (even3_shape h hS hq2 hs2 (by omega))
    (even3_equation h hS hq2 hs2 (by omega))

/-- **No even three-prime core.** If `n` is a member whose prime factors are exactly `2, q, s`
(odd, distinct), then some exponent equals `1`. -/
theorem not_core_even_three_prime {n q s : ℕ} (h : A n) (hS : n.primeFactors = {2, q, s})
    (hq2 : q ≠ 2) (hs2 : s ≠ 2) (hqs : q ≠ s)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) : False := by
  have mem : ∀ p ∈ ({2, q, s} : Finset ℕ), p ∈ n.primeFactors := fun p hp => hS ▸ hp
  have hq := Nat.prime_of_mem_primeFactors (mem q (by simp))
  have hs := Nat.prime_of_mem_primeFactors (mem s (by simp))
  have five : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 3 → 5 ≤ p := fun p hp h2 h3 => by
    have := hp.two_le
    rcases (by omega : p = 4 ∨ 5 ≤ p ∨ p = 2 ∨ p = 3) with h4 | h5 | h | h
    · subst h4; norm_num at hp
    · exact h5
    · exact absurd h h2
    · exact absurd h h3
  have hswap : ({2, q, s} : Finset ℕ) = {2, s, q} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  by_cases hq3 : q = 3
  · subst hq3; exact not_core_two_three_prime h hS ⟨hs2, Ne.symm hqs⟩ hpow
  by_cases hs3 : s = 3
  · subst hs3; exact not_core_two_three_prime h (hS.trans hswap) ⟨hq2, hqs⟩ hpow
  rcases lt_or_gt_of_ne hqs with hlt | hgt
  · exact not_core_even_three_prime_lt h hS (five q hq hq2 hq3) hlt hpow
  · exact not_core_even_three_prime_lt h (hS.trans hswap) (five s hs hs2 hs3) hgt hpow

/-- **Corollary.** A member that is its own core (every exponent `≥ 2`) and has at most three
prime factors is `108`. -/
theorem eq_108_of_card_primeFactors_le_three {n : ℕ} (h : A n)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) (hcard : n.primeFactors.card ≤ 3) :
    n = 108 := by
  rcases (by omega : n.primeFactors.card ≤ 2 ∨ n.primeFactors.card = 3) with h2 | h3
  · exact eq_108_of_card_primeFactors_le_two h hpow h2
  rcases Nat.even_or_odd n with hev | hodd
  · exfalso
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.2 ⟨Nat.prime_two, even_iff_two_dvd.1 hev, h.1.ne'⟩
    obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.1 h3
    rw [hS] at h2mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at h2mem
    rcases h2mem with rfl | rfl | rfl
    · exact not_core_even_three_prime h hS (Ne.symm hxy) (Ne.symm hxz) hyz hpow
    · have : ({x, 2, z} : Finset ℕ) = {2, x, z} := Finset.insert_comm _ _ _
      exact not_core_even_three_prime h (hS.trans this) hxy (Ne.symm hyz) hxz hpow
    · have : ({x, y, 2} : Finset ℕ) = {2, x, y} := by
        ext t; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      exact not_core_even_three_prime h (hS.trans this) hxz hyz hxy hpow
  · exact absurd h3 (card_primeFactors_ne_three_of_odd h hodd hpow)

end Even3Main

end OeisA63880
