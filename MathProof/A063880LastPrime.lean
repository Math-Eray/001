import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Lemma A2 (last-prime recovery) for A063880 local ratios

`r(p,2) = (p²+p+1)/(p²+1)` and `r(p,3) = (p²+1)/(p²−p+1)` are already in lowest terms, so if a
reduced fraction `A/B` equals either one then `A − B = p`.  (Session 2026-12-02, research/a063880.)
-/

namespace OeisA63880LastPrime

/-- Two reduced fractions of naturals that are equal as rationals have equal numerators and
denominators. -/
theorem eq_of_reduced {A B n d : ℕ} (hAB : A.Coprime B) (hnd : n.Coprime d)
    (h : A * d = n * B) : A = n ∧ B = d := by
  have h1 : A ∣ n := by
    have : A ∣ n * B := ⟨d, h.symm⟩
    exact hAB.dvd_of_dvd_mul_right this
  have h2 : n ∣ A := by
    have : n ∣ A * d := ⟨B, h⟩
    exact hnd.dvd_of_dvd_mul_right this
  have hA : A = n := Nat.dvd_antisymm h1 h2
  subst hA
  rcases Nat.eq_zero_or_pos A with h0 | hpos
  · subst h0
    -- A = 0: coprimality forces B = 1 and d = 1
    have hB : B = 1 := by simpa using hAB
    have hd : d = 1 := by simpa using hnd
    exact ⟨rfl, hB.trans hd.symm⟩
  · exact ⟨rfl, (Nat.eq_of_mul_eq_mul_left hpos h).symm⟩

theorem coprime_C_plus_B (p : ℕ) : (p ^ 2 + p + 1).Coprime (p ^ 2 + 1) := by
  have : p ^ 2 + p + 1 = p + (p ^ 2 + 1) := by ring
  rw [this, Nat.coprime_add_self_left]
  have h : p ^ 2 + 1 = 1 + p * p := by ring
  rw [Nat.Coprime, h, Nat.gcd_add_mul_right_right]
  simp

theorem coprime_B_C_minus (p : ℕ) (hp : 1 ≤ p) : (p ^ 2 + 1).Coprime (p ^ 2 - p + 1) := by
  have hle : p ≤ p ^ 2 := by nlinarith
  have : p ^ 2 + 1 = p + (p ^ 2 - p + 1) := by omega
  rw [this, Nat.coprime_add_self_left]
  have h2 : p ^ 2 - p + 1 = 1 + (p - 1) * p := by
    have : p ^ 2 = p * p := by ring
    rcases p with _ | k
    · omega
    · simp only [Nat.add_sub_cancel, this]; ring_nf; omega
  rw [Nat.Coprime, h2, Nat.gcd_add_mul_right_right]
  simp

/-- **Lemma A2, exponent 2.** -/
theorem last_prime_e2 {A B p : ℕ} (hAB : A.Coprime B)
    (h : A * (p ^ 2 + 1) = (p ^ 2 + p + 1) * B) :
    A = p ^ 2 + p + 1 ∧ B = p ^ 2 + 1 ∧ A - B = p := by
  obtain ⟨h1, h2⟩ := eq_of_reduced hAB (coprime_C_plus_B p) h
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; omega

/-- **Lemma A2, exponent 3.** -/
theorem last_prime_e3 {A B p : ℕ} (hp : 1 ≤ p) (hAB : A.Coprime B)
    (h : A * (p ^ 2 - p + 1) = (p ^ 2 + 1) * B) :
    A = p ^ 2 + 1 ∧ B = p ^ 2 - p + 1 ∧ A - B = p := by
  obtain ⟨h1, h2⟩ := eq_of_reduced hAB (coprime_B_C_minus p hp) h
  refine ⟨h1, h2, ?_⟩
  have hle : p ≤ p ^ 2 := by nlinarith
  rw [h1, h2]; omega

end OeisA63880LastPrime
