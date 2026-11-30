import MathProof.A063880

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

end Even3Abstract

end OeisA63880
