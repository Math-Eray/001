/-
Erdős–Straus Conjecture (4/n = 1/x + 1/y + 1/z):
Gauss-Composition Type I Parametric Families, Universal Residue-Class Prime Infinitude,
and Universal Type I Square-Freeness.

Zero `sorry`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ErdosStraus

/-- `HasErdosStraus n` means `4 / n = 1 / x + 1 / y + 1 / z` for positive integers `x, y, z`. -/
def HasErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- Cleared-denominator criterion over `ℤ` for `HasErdosStraus`. -/
theorem hasErdosStraus_of_int {n x y z : ℤ}
    (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (heq : 4 * x * y * z = n * (y * z + x * z + x * y)) :
    HasErdosStraus n.toNat := by
  refine ⟨x.toNat, y.toNat, z.toNat, by omega, by omega, by omega, ?_⟩
  have hn' : (n.toNat : ℚ) = (n : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hx' : (x.toNat : ℚ) = (x : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hy' : (y.toNat : ℚ) = (y : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  have hz' : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  rw [hn', hx', hy', hz']
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hx0 : (x : ℚ) ≠ 0 := by exact_mod_cast (by omega : x ≠ 0)
  have hy0 : (y : ℚ) ≠ 0 := by exact_mod_cast (by omega : y ≠ 0)
  have hz0 : (z : ℚ) ≠ 0 := by exact_mod_cast (by omega : z ≠ 0)
  field_simp [hn0, hx0, hy0, hz0]
  have heqQ : (4 : ℚ) * x * y * z = n * (y * z + x * z + x * y) := by exact_mod_cast heq
  linarith

/-! ## Section 1: Gauss Composition Identity & Master Type I Theorem (Theorem 1) -/

/-- **Lemma 2.1 (Gauss Composition Identity):**
For conjugate binary quadratic forms `Q(x,y) = r x^2 + 2 k x y + t y^2` and
`Qbar(u,v) = r u^2 - 2 k u v + t v^2` of discriminant `-4 (r t - k^2)`. -/
theorem gauss_composition_identity (r k t x y u v : ℤ) :
    (r * x ^ 2 + 2 * k * x * y + t * y ^ 2) * (r * u ^ 2 - 2 * k * u * v + t * v ^ 2) =
      (r * x * u + k * (y * u - x * v) - t * y * v) ^ 2 +
        (r * t - k ^ 2) * (x * v + y * u) ^ 2 := by
  ring

/-- Automatic positivity of `C * E - B` in any Type I representation. -/
theorem typeI_ce_sub_b_pos {B C D E F n : ℤ}
    (hB : 0 < B) (hC : 0 < C) (hF : 0 < F) (hn : 0 < n)
    (hFE : F * E = 4 * B ^ 2 * D + 1) (hn_eq : n = 4 * B * C * D - F) :
    0 < C * E - B := by
  have hmul : F * (C * E - B) = B * n + C := by
    linear_combination C * hFE - B * hn_eq
  have hpos : 0 < F * (C * E - B) := by
    rw [hmul]
    nlinarith
  nlinarith

/-- **Master Type I Decomposition:**
If `F * E = 4 B^2 D + 1` and `n = 4 B C D - F > 0`, then `4/n` has the explicit Type I
decomposition `1/(BCD) + 1/(CD(CE-B)) + 1/(BD(CE-B)n)`. -/
theorem typeI_master_es {B C D E F n : ℤ}
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F) (hn : 0 < n)
    (hFE : F * E = 4 * B ^ 2 * D + 1) (hn_eq : n = 4 * B * C * D - F) :
    HasErdosStraus n.toNat := by
  have hCE : 0 < C * E - B := typeI_ce_sub_b_pos hB hC hF hn hFE hn_eq
  refine hasErdosStraus_of_int (x := B * C * D) (y := C * D * (C * E - B))
    (z := B * D * (C * E - B) * n) hn (by positivity) (by positivity) (by positivity) ?_
  have key : E * n + 1 = 4 * B * D * (C * E - B) := by
    linear_combination E * hn_eq - hFE
  linear_combination -(B * C ^ 2 * D ^ 2 * (C * E - B) * n) * key

/-- When `n = p` is a prime with `F < p`, the Master Type I decomposition is strictly
Elsholtz–Tao Type I: `p` divides neither `X = BCD` nor `Y = CD(CE - B)`. -/
theorem typeI_master_is_typeI {B C D E F : ℤ} {p : ℕ}
    (hp : Nat.Prime p)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) (hF : 0 < F) (hFp : F < p)
    (hFE : F * E = 4 * B ^ 2 * D + 1) (hn_eq : (p : ℤ) = 4 * B * C * D - F) :
    ¬ ((p : ℤ) ∣ B * C * D) ∧ ¬ ((p : ℤ) ∣ C * D * (C * E - B)) := by
  have h4X : 4 * (B * C * D) = (p : ℤ) + F := by linarith
  have hX_lt : B * C * D < p := by linarith
  have hX_pos : 0 < B * C * D := by positivity
  have hp_ndvd_X : ¬ ((p : ℤ) ∣ B * C * D) := by
    intro hdiv
    exact absurd (Int.le_of_dvd hX_pos hdiv) (by omega)
  have hBD : 1 ≤ B * D := by nlinarith
  have hC_lt : C < p := by nlinarith
  have hp_ndvd_C : ¬ ((p : ℤ) ∣ C) := by
    intro hdiv
    exact absurd (Int.le_of_dvd hC hdiv) (by omega)
  have hp_ndvd_CD : ¬ ((p : ℤ) ∣ C * D) := by
    intro hdiv
    exact hp_ndvd_X (dvd_trans hdiv ⟨B, by ring⟩)
  have hp_ndvd_CEB : ¬ ((p : ℤ) ∣ C * E - B) := by
    intro hdiv
    have hmul : F * (C * E - B) = B * p + C := by
      linear_combination C * hFE - B * hn_eq
    have hp_dvd_mul : (p : ℤ) ∣ F * (C * E - B) := dvd_mul_of_dvd_right hdiv F
    rw [hmul] at hp_dvd_mul
    have hp_dvd_Bp : (p : ℤ) ∣ B * p := dvd_mul_left (p : ℤ) B
    have hp_dvd_C : (p : ℤ) ∣ C := by
      have := dvd_sub hp_dvd_mul hp_dvd_Bp
      simpa using this
    exact hp_ndvd_C hp_dvd_C
  have hp_primeZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine ⟨hp_ndvd_X, ?_⟩
  intro hdiv
  rcases hp_primeZ.dvd_or_dvd hdiv with h1 | h2
  · exact hp_ndvd_CD h1
  · exact hp_ndvd_CEB h2

/-- **Theorem 1 (Master Gauss-Composition Type I Theorem):**
Any conjugate binary quadratic form pair with `rxu + k(yu - xv) - tyv = ±1` and `xv + yu = 2B`
produces an explicit factorization-free Erdős–Straus decomposition. -/
theorem gauss_composition_es {r k t x y u v B C : ℤ}
    (hB : 0 < B) (hC : 0 < C)
    (hD : 0 < r * t - k ^ 2)
    (hF : 0 < r * x ^ 2 + 2 * k * x * y + t * y ^ 2)
    (hdet : (r * x * u + k * (y * u - x * v) - t * y * v) ^ 2 = 1)
    (h2B : x * v + y * u = 2 * B)
    (hn : 0 < 4 * B * C * (r * t - k ^ 2) - (r * x ^ 2 + 2 * k * x * y + t * y ^ 2)) :
    HasErdosStraus (4 * B * C * (r * t - k ^ 2) - (r * x ^ 2 + 2 * k * x * y + t * y ^ 2)).toNat := by
  have hFE : (r * x ^ 2 + 2 * k * x * y + t * y ^ 2) * (r * u ^ 2 - 2 * k * u * v + t * v ^ 2) =
      4 * B ^ 2 * (r * t - k ^ 2) + 1 := by
    rw [gauss_composition_identity, hdet, h2B]
    ring
  exact typeI_master_es hB hC hD hF hn hFE rfl

/-! ## Section 2: Explicit Polynomial Families `F_NP`, `P_2`, `P_2^+`, and `F_IQ` (Theorem 2) -/

/-- **Theorem 2a (Non-Principal `B`-Lifted Family `F_NP`):**
Specialization `x = 1, y = 0, u = 1, v = 2B`, `F = 2Bk + ε`, `D = Ft - k^2`, `E = 4B^2t - 2Bk + ε`. -/
theorem fnp_es {B k ε t C : ℤ}
    (hB : 0 < B) (hC : 0 < C) (hε : ε ^ 2 = 1)
    (hF : 0 < 2 * B * k + ε)
    (hD : 0 < (2 * B * k + ε) * t - k ^ 2)
    (hn : 0 < 4 * B * C * ((2 * B * k + ε) * t - k ^ 2) - (2 * B * k + ε)) :
    HasErdosStraus (4 * B * C * ((2 * B * k + ε) * t - k ^ 2) - (2 * B * k + ε)).toNat := by
  have hFE : (2 * B * k + ε) * (4 * B ^ 2 * t - 2 * B * k + ε) =
      4 * B ^ 2 * ((2 * B * k + ε) * t - k ^ 2) + 1 := by
    linear_combination hε
  exact typeI_master_es hB hC hD hF hn hFE rfl

/-- The uniquely universal `B = 2` cubic family `P_2(k, t, C) = 8 C ((4k - 1)t - k^2) - (4k - 1)`. -/
def P2 (k t C : ℕ) : ℕ :=
  8 * C * ((4 * k - 1) * t - k ^ 2) - (4 * k - 1)

/-- Automatic positivity of `P_2`: `k^2 < (4k - 1)t` automatically forces `4t ≥ k + 1`
and hence `8 C D > 4k - 1`. -/
theorem p2_pos_int {k t C : ℤ} (hk : 1 ≤ k) (hC : 1 ≤ C) (hD : 0 < (4 * k - 1) * t - k ^ 2) :
    0 < 8 * C * ((4 * k - 1) * t - k ^ 2) - (4 * k - 1) := by
  have h4t : k + 1 ≤ 4 * t := by
    by_contra hlt
    have hle : 4 * t ≤ k := by omega
    have : 4 * ((4 * k - 1) * t) ≤ (4 * k - 1) * k := by nlinarith
    nlinarith
  have h8D : 4 * k - 1 < 8 * ((4 * k - 1) * t - k ^ 2) := by nlinarith
  nlinarith

/-- Integer cast of `P_2(k, t, C)`. -/
private theorem p2_cast {k t C : ℕ} (hk : 1 ≤ k) (hC : 1 ≤ C) (hD : k ^ 2 < (4 * k - 1) * t) :
    ((P2 k t C : ℕ) : ℤ) =
      8 * (C : ℤ) * ((4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2) - (4 * (k : ℤ) - 1) := by
  have h4k : 1 ≤ 4 * k := by omega
  have hDZ : (0 : ℤ) < (4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2 := by
    have h1 : (k : ℤ) ^ 2 < ((4 * k - 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hD
    rw [Nat.cast_sub h4k] at h1
    push_cast at h1
    linarith
  have hnZ : (0 : ℤ) < 8 * (C : ℤ) * ((4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2) - (4 * (k : ℤ) - 1) :=
    p2_pos_int (by exact_mod_cast hk) (by exact_mod_cast hC) hDZ
  have hD_cast : (((4 * k - 1) * t - k ^ 2 : ℕ) : ℤ) = (4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2 := by
    rw [Nat.cast_sub (le_of_lt hD), Nat.cast_mul, Nat.cast_sub h4k]
    push_cast
    ring
  have hF_le : 4 * k - 1 ≤ 8 * C * ((4 * k - 1) * t - k ^ 2) := by
    zify [h4k]
    rw [hD_cast]
    linarith
  unfold P2
  rw [Nat.cast_sub hF_le, Nat.cast_mul, Nat.cast_mul, hD_cast, Nat.cast_sub h4k]
  push_cast
  ring

/-- **Corollary 3.1(1) (`P_2` Cubic Family):**
For all `k ≥ 1`, `C ≥ 1`, and `k^2 < (4k - 1)t`, `P_2(k, t, C)` is positive, `≡ 1 (mod 4)`,
and satisfies the Erdős–Straus conjecture via a Type I (`B = 2`) decomposition. -/
theorem p2_es {k t C : ℕ} (hk : 1 ≤ k) (hC : 1 ≤ C) (hD : k ^ 2 < (4 * k - 1) * t) :
    HasErdosStraus (P2 k t C) ∧ P2 k t C % 4 = 1 := by
  have h4k : 1 ≤ 4 * k := by omega
  have hDZ : (0 : ℤ) < (4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2 := by
    have h1 : (k : ℤ) ^ 2 < ((4 * k - 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hD
    rw [Nat.cast_sub h4k] at h1
    push_cast at h1
    linarith
  have hnZ : (0 : ℤ) < 8 * (C : ℤ) * ((4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2) - (4 * (k : ℤ) - 1) :=
    p2_pos_int (by exact_mod_cast hk) (by exact_mod_cast hC) hDZ
  have hcast := p2_cast hk hC hD
  have hES : HasErdosStraus (P2 k t C) := by
    have h := fnp_es (B := 2) (k := k) (ε := -1) (t := t) (C := C)
      (by omega) (by omega) (by norm_num) (by omega) (by linarith) (by linarith)
    have htoNat : (4 * 2 * (C : ℤ) * ((2 * 2 * (k : ℤ) + (-1)) * t - (k : ℤ) ^ 2) -
        (2 * 2 * (k : ℤ) + (-1))).toNat = P2 k t C := by
      have : 4 * 2 * (C : ℤ) * ((2 * 2 * (k : ℤ) + (-1)) * t - (k : ℤ) ^ 2) -
          (2 * 2 * (k : ℤ) + (-1)) = (P2 k t C : ℤ) := by
        rw [hcast]; ring
      rw [this, Int.toNat_natCast]
    rwa [htoNat] at h
  have hmod : P2 k t C % 4 = 1 := by
    have hZ : ((P2 k t C : ℤ)) % 4 = 1 := by
      rw [hcast]
      have : 8 * (C : ℤ) * ((4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2) - (4 * (k : ℤ) - 1) =
          4 * (2 * (C : ℤ) * ((4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2) - (k : ℤ)) + 1 := by ring
      rw [this]
      omega
    omega
  exact ⟨hES, hmod⟩

/-- The completely unconstrained `1 (mod 8)` cubic family `P_2^+(m, s, C)` for `m ≥ 1, s ≥ 0, C ≥ 1`. -/
def P2Plus (m s C : ℕ) : ℕ :=
  8 * C * (4 * m ^ 2 - m + (8 * m - 1) * s) - (8 * m - 1)

private theorem p2_plus_D_lt {m s : ℕ} (hm : 1 ≤ m) :
    (2 * m) ^ 2 < (4 * (2 * m) - 1) * (m + s) := by
  have h1 : 1 ≤ 4 * (2 * m) := by omega
  zify [h1]
  nlinarith

/-- `P_2^+(m, s, C)` coincides with `P_2(2m, m + s, C)` and requires zero inequality constraints. -/
theorem p2_plus_eq_p2 {m s C : ℕ} (hm : 1 ≤ m) :
    P2Plus m s C = P2 (2 * m) (m + s) C := by
  unfold P2Plus P2
  have hD_lt : (2 * m) ^ 2 < (4 * (2 * m) - 1) * (m + s) := p2_plus_D_lt hm
  have hD : (4 * (2 * m) - 1) * (m + s) - (2 * m) ^ 2 = 4 * m ^ 2 - m + (8 * m - 1) * s := by
    zify [show 1 ≤ 4 * (2 * m) by omega, show 1 ≤ 8 * m by omega,
          show m ≤ 4 * m ^ 2 by nlinarith, le_of_lt hD_lt]
    ring
  have hF : 4 * (2 * m) - 1 = 8 * m - 1 := by omega
  rw [hD, hF]

/-- **Corollary 3.1(2) (Unconstrained `P_2^+` Family):**
For **all** `m ≥ 1`, `s ≥ 0`, `C ≥ 1`, `P_2^+(m, s, C) ≡ 1 (mod 8)` and satisfies Erdős–Straus. -/
theorem p2_plus_es {m s C : ℕ} (hm : 1 ≤ m) (hC : 1 ≤ C) :
    HasErdosStraus (P2Plus m s C) ∧ P2Plus m s C % 8 = 1 := by
  have hD := p2_plus_D_lt (s := s) hm
  have h := p2_es (k := 2 * m) (t := m + s) (C := C) (by omega) hC hD
  rw [← p2_plus_eq_p2 hm] at h
  refine ⟨h.1, ?_⟩
  have hcast := p2_cast (k := 2 * m) (t := m + s) (C := C) (by omega) hC hD
  rw [← p2_plus_eq_p2 hm] at hcast
  have hZ : ((P2Plus m s C : ℤ)) % 8 = 1 := by
    rw [hcast]
    have : 8 * (C : ℤ) * ((4 * ((2 * m : ℕ) : ℤ) - 1) * ((m + s : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) ^ 2) -
        (4 * ((2 * m : ℕ) : ℤ) - 1) =
        8 * ((C : ℤ) * ((4 * ((2 * m : ℕ) : ℤ) - 1) * ((m + s : ℕ) : ℤ) - ((2 * m : ℕ) : ℤ) ^ 2) - (m : ℤ)) + 1 := by
      push_cast; ring
    rw [this]
    omega
  omega

/-- **Section 3.2 (Even-`D` Principal Imaginary-Quadratic Family `F_IQ`):**
For `u ≡ v (mod 2)` and `C ≥ 1`, `B = u + v + 1`, `D = (2u+1)(2v+1) + 1` (even),
`F = 2 B (2v+1) + 1 ≡ 3 (mod 4)`, `n = 4 B C D - F ≡ 1 (mod 4)`. -/
theorem fiq_evenD_es {u v C : ℕ} (hpar : u % 2 = v % 2) (hC : 1 ≤ C) :
    let B := u + v + 1
    let D := (2 * u + 1) * (2 * v + 1) + 1
    let F := 2 * B * (2 * v + 1) + 1
    let n := 4 * B * C * D - F
    2 ∣ D ∧ n % 4 = 1 ∧ HasErdosStraus n := by
  intro B D F n
  have hDeven : 2 ∣ D := by
    refine ⟨2 * u * v + u + v + 1, ?_⟩
    dsimp [D]; ring
  have hF_lt : F < 4 * B * C * D := by
    have h1 : F < 4 * B * D := by
      have hdiff : (4 * (B : ℤ) * D) - (F : ℤ) =
          2 * (B : ℤ) * (2 * (v : ℤ) + 1) * (4 * (u : ℤ) + 1) + 4 * (B : ℤ) - 1 := by
        dsimp [B, D, F]; ring
      have hterm : (0 : ℤ) ≤ 2 * (B : ℤ) * (2 * (v : ℤ) + 1) * (4 * (u : ℤ) + 1) := by
        dsimp [B]; positivity
      have hB1 : (1 : ℤ) ≤ (B : ℤ) := by dsimp [B]; omega
      have hgt : (F : ℤ) < 4 * (B : ℤ) * D := by linarith
      exact_mod_cast hgt
    have h2 : 4 * B * D ≤ 4 * B * C * D := by
      have : 4 * B * D * 1 ≤ 4 * B * D * C := Nat.mul_le_mul_left _ hC
      linarith
    omega
  have hBodd : B % 2 = 1 := by dsimp [B]; omega
  have hFmod : F % 4 = 3 := by
    have hprod : (B * (2 * v + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hBodd]; omega
    dsimp [F]
    have h2 : 2 * B * (2 * v + 1) = 2 * (B * (2 * v + 1)) := by ring
    rw [h2]; omega
  have hnmod : n % 4 = 1 := by
    have hZ : (n : ℤ) = 4 * ((B : ℤ) * C * D) - (F : ℤ) := by
      dsimp [n]
      rw [Nat.cast_sub (le_of_lt hF_lt)]
      push_cast; ring
    have hFZ : (F : ℤ) % 4 = 3 := by exact_mod_cast hFmod
    have : (n : ℤ) % 4 = 1 := by rw [hZ]; omega
    omega
  have hES : HasErdosStraus n := by
    have hD_pos : (0 : ℤ) < 1 * (D : ℤ) - 0 ^ 2 := by
      have : 1 * (D : ℤ) - 0 ^ 2 = (D : ℤ) := by ring
      rw [this]; dsimp [D]; positivity
    have hF_eq : 1 * (2 * (v : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (v : ℤ) + 1) * 1 + (D : ℤ) * 1 ^ 2 = (F : ℤ) := by
      dsimp [B, D, F]; ring
    have hF_pos : (0 : ℤ) < 1 * (2 * (v : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (v : ℤ) + 1) * 1 + (D : ℤ) * 1 ^ 2 := by
      rw [hF_eq]; dsimp [F]; positivity
    have hn_eq_Z : 4 * (B : ℤ) * (C : ℤ) * (1 * (D : ℤ) - 0 ^ 2) -
        (1 * (2 * (v : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (v : ℤ) + 1) * 1 + (D : ℤ) * 1 ^ 2) = (n : ℤ) := by
      rw [hF_eq]
      dsimp [n]
      rw [Nat.cast_sub (le_of_lt hF_lt)]
      push_cast; ring
    have hn_pos : (0 : ℤ) < 4 * (B : ℤ) * (C : ℤ) * (1 * (D : ℤ) - 0 ^ 2) -
        (1 * (2 * (v : ℤ) + 1) ^ 2 + 2 * 0 * (2 * (v : ℤ) + 1) * 1 + (D : ℤ) * 1 ^ 2) := by
      rw [hn_eq_Z]
      have : 0 < n := by dsimp [n]; omega
      exact_mod_cast this
    have hZ := gauss_composition_es
      (r := 1) (k := 0) (t := (D : ℤ))
      (x := (2 * (v : ℤ) + 1)) (y := 1)
      (u := (2 * (u : ℤ) + 1)) (v := 1)
      (B := (B : ℤ)) (C := (C : ℤ))
      (by dsimp [B]; omega) (by omega)
      hD_pos hF_pos
      (by dsimp [D]; ring)
      (by dsimp [B]; ring)
      hn_pos
    rw [hn_eq_Z, Int.toNat_natCast] at hZ
    exact hZ
  exact ⟨hDeven, hnmod, hES⟩

/-! ## Section 3: Universal Type I Square-Freeness (Theorem 4) -/

/-- **Theorem 4 (Universal Type I Square-Freeness):**
For **every** `B ≥ 1`, if `F ≡ 3 (mod 4)` and `F * E = 4 B^2 D + 1`, then `n = 4 B C D - F`
is never a perfect square. -/
theorem typeI_not_square {B C D E F : ℕ}
    (hD : 0 < D) (hF3 : F % 4 = 3)
    (hFE : F * E = 4 * B ^ 2 * D + 1)
    {m : ℕ} (hsq : 4 * B * C * D = F + m ^ 2) : False := by
  have hFodd : Odd F := ⟨F / 2, by omega⟩
  let a := D.factorization 2
  let D0 := D / 2 ^ a
  have hpow_dvd : 2 ^ a ∣ D := Nat.ordProj_dvd D 2
  have hD_eq : D = 2 ^ a * D0 := (Nat.mul_div_cancel' hpow_dvd).symm
  have hD0_odd : Odd D0 := by
    have hnot2 : ¬ (2 ∣ D0) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    exact Nat.odd_iff.mpr (by omega)
  have hcop_DF : Nat.Coprime D F := by
    refine Nat.coprime_of_dvd' ?_
    intro q _hq hqD hqF
    have h1 : q ∣ F * E := dvd_mul_of_dvd_left hqF E
    rw [hFE] at h1
    have h2 : q ∣ 4 * B ^ 2 * D := dvd_mul_of_dvd_right hqD (4 * B ^ 2)
    exact (Nat.dvd_add_right h2).mp h1
  have hcop_D0F : Nat.Coprime D0 F :=
    hcop_DF.coprime_dvd_left (by rw [hD_eq]; exact dvd_mul_left D0 (2 ^ a))
  -- Step 1: jacobiSym D F = -1
  have hJ_DF : jacobiSym (D : ℤ) F = -1 := by
    have h2B_cop : Nat.Coprime (2 * B) F := by
      refine Nat.coprime_of_dvd' ?_
      intro q _hq hq2B hqF
      have h1 : q ∣ F * E := dvd_mul_of_dvd_left hqF E
      rw [hFE] at h1
      have h2 : q ∣ 4 * B ^ 2 * D := by
        have hsqq : q ∣ (2 * B) * (2 * B) := dvd_mul_of_dvd_left hq2B (2 * B)
        have : 4 * B ^ 2 * D = (2 * B) * (2 * B) * D := by ring
        rw [this]
        exact dvd_mul_of_dvd_left hsqq D
      exact (Nat.dvd_add_right h2).mp h1
    have hsq_one : jacobiSym ((2 * (B : ℤ)) ^ 2) F = 1 := by
      rw [jacobiSym.pow_left, jacobiSym.sq_one]
      have hgcd : Int.gcd (2 * (B : ℤ)) (F : ℤ) = 1 := by
        have : (2 * (B : ℤ)) = ((2 * B : ℕ) : ℤ) := by push_cast; ring
        rw [this, Int.gcd_natCast_natCast]
        exact h2B_cop
      exact hgcd
    have hmod_neg1 : jacobiSym ((2 * (B : ℤ)) ^ 2 * (D : ℤ)) F = jacobiSym (-1 : ℤ) F := by
      rw [jacobiSym.mod_left, jacobiSym.mod_left (-1 : ℤ)]
      congr 1
      have hZ : (F : ℤ) * (E : ℤ) = (2 * (B : ℤ)) ^ 2 * (D : ℤ) + 1 := by
        have : (F : ℤ) * (E : ℤ) = 4 * (B : ℤ) ^ 2 * (D : ℤ) + 1 := by exact_mod_cast hFE
        linarith
      have hcong : ((2 * (B : ℤ)) ^ 2 * (D : ℤ)) ≡ -1 [ZMOD (F : ℤ)] := by
        rw [Int.modEq_iff_dvd]
        exact ⟨-E, by linarith⟩
      exact hcong
    rw [jacobiSym.mul_left, hsq_one, one_mul, jacobiSym.at_neg_one hFodd] at hmod_neg1
    rw [ZMod.χ₄_nat_three_mod_four hF3] at hmod_neg1
    exact hmod_neg1
  -- Step 2: jacobiSym (-F) D0 = 1
  have hJ_negF_D0 : jacobiSym (-(F : ℤ)) D0 = 1 := by
    have hcop_mD0 : Nat.Coprime m D0 := by
      refine Nat.coprime_of_dvd' ?_
      intro q _hq hqm hqD0
      have hqD : q ∣ D := dvd_trans hqD0 (by rw [hD_eq]; exact dvd_mul_left D0 (2 ^ a))
      have hq1 : q ∣ 4 * B * C * D := dvd_mul_of_dvd_right hqD (4 * B * C)
      rw [hsq] at hq1
      have hqm2 : q ∣ m ^ 2 := dvd_pow hqm (by norm_num)
      have hqF : q ∣ F := (Nat.dvd_add_left hqm2).mp hq1
      have hq_gcd : q ∣ Nat.gcd D0 F := Nat.dvd_gcd hqD0 hqF
      rwa [hcop_D0F] at hq_gcd
    have hcong : ((m : ℤ) ^ 2) ≡ -(F : ℤ) [ZMOD (D0 : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      have hsqZ : 4 * (B : ℤ) * (C : ℤ) * (D : ℤ) = (F : ℤ) + (m : ℤ) ^ 2 := by exact_mod_cast hsq
      have hDZ : (D : ℤ) = (2 : ℤ) ^ a * (D0 : ℤ) := by exact_mod_cast hD_eq
      exact ⟨-(4 * (B : ℤ) * (C : ℤ) * (2 : ℤ) ^ a), by nlinarith⟩
    have h1 : jacobiSym ((m : ℤ) ^ 2) D0 = jacobiSym (-(F : ℤ)) D0 := by
      rw [jacobiSym.mod_left, jacobiSym.mod_left (-(F : ℤ))]
      congr 1
    rw [jacobiSym.pow_left, jacobiSym.sq_one] at h1
    · exact h1.symm
    · rw [Int.gcd_natCast_natCast]; exact hcop_mD0
  -- Step 3: Quadratic reciprocity gives jacobiSym (-F) D0 = jacobiSym D0 F
  have hQR : jacobiSym (-(F : ℤ)) D0 = jacobiSym (D0 : ℤ) F := by
    rw [show -(F : ℤ) = -1 * (F : ℤ) by ring, jacobiSym.mul_left,
        jacobiSym.at_neg_one hD0_odd]
    rw [jacobiSym.quadratic_reciprocity hFodd hD0_odd]
    have hpow : (-1 : ℤ) ^ (F / 2 * (D0 / 2)) = ZMod.χ₄ D0 := by
      have hD0_mod2 := Nat.odd_iff.mp hD0_odd
      have hF2 : F / 2 % 2 = 1 := by omega
      have h1 : D0 % 4 = 1 ∨ D0 % 4 = 3 := by omega
      rcases h1 with hD1 | hD3
      · rw [ZMod.χ₄_nat_one_mod_four hD1]
        have hD02 : D0 / 2 = 2 * (D0 / 4) := by omega
        have heven : Even (F / 2 * (D0 / 2)) := by
          refine ⟨F / 2 * (D0 / 4), ?_⟩
          rw [hD02]; ring
        exact Even.neg_one_pow heven
      · rw [ZMod.χ₄_nat_three_mod_four hD3]
        have hodd : Odd (F / 2 * (D0 / 2)) := by
          refine ⟨(F / 2 * (D0 / 2)) / 2, ?_⟩
          have : (D0 / 2) % 2 = 1 := by omega
          have : (F / 2 * (D0 / 2)) % 2 = 1 := by
            rw [Nat.mul_mod, hF2, this]
          omega
        exact Odd.neg_one_pow hodd
    rw [hpow]
    have hchi_sq : ZMod.χ₄ D0 * ZMod.χ₄ D0 = 1 := by
      have h1 : D0 % 4 = 1 ∨ D0 % 4 = 3 := by
        have := Nat.odd_iff.mp hD0_odd; omega
      rcases h1 with hD1 | hD3
      · rw [ZMod.χ₄_nat_one_mod_four hD1]; norm_num
      · rw [ZMod.χ₄_nat_three_mod_four hD3]; norm_num
    linear_combination jacobiSym (D0 : ℤ) F * hchi_sq
  -- Step 4: Force jacobiSym (2^a) F = -1, hence a odd and F ≡ 3 (mod 8)
  have hJ_D0F : jacobiSym (D0 : ℤ) F = 1 := by rw [← hQR, hJ_negF_D0]
  have hJ_2aF : jacobiSym ((2 : ℤ) ^ a) F = -1 := by
    have hDZ : (D : ℤ) = (2 : ℤ) ^ a * (D0 : ℤ) := by exact_mod_cast hD_eq
    rw [hDZ, jacobiSym.mul_left, hJ_D0F, mul_one] at hJ_DF
    exact hJ_DF
  have ha_odd : a % 2 = 1 := by
    by_contra h
    have ha_even : a % 2 = 0 := by omega
    rw [jacobiSym.pow_left] at hJ_2aF
    have hsq2 : jacobiSym (2 : ℤ) F ^ a = (jacobiSym (2 : ℤ) F ^ 2) ^ (a / 2) := by
      rw [← pow_mul, show 2 * (a / 2) = a by omega]
    rw [hsq2] at hJ_2aF
    have h2 : jacobiSym (2 : ℤ) F ^ 2 = 1 := by
      rw [jacobiSym.at_two hFodd]
      have h8 : F % 8 = 3 ∨ F % 8 = 7 := by omega
      rcases h8 with h3 | h7
      · rw [ZMod.χ₈_nat_mod_eight, h3]; decide
      · rw [ZMod.χ₈_nat_mod_eight, h7]; decide
    rw [h2, one_pow] at hJ_2aF
    norm_num at hJ_2aF
  have hF_mod8 : F % 8 = 3 := by
    have h8 : F % 8 = 3 ∨ F % 8 = 7 := by omega
    rcases h8 with h3 | h7
    · exact h3
    · rw [jacobiSym.pow_left, jacobiSym.at_two hFodd, ZMod.χ₈_nat_mod_eight, h7] at hJ_2aF
      norm_num at hJ_2aF
  -- Step 5: 2 ∣ D implies 8 ∣ 4 B C D, so m^2 ≡ -F ≡ 5 (mod 8), impossible!
  have h2D : 2 ∣ D := by
    rw [hD_eq]
    have ha_pos : 1 ≤ a := by omega
    exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) D0
  have h8_lhs : (4 * B * C * D) % 8 = 0 := by
    rcases h2D with ⟨d', hd'⟩
    have : 4 * B * C * D = 8 * (B * C * d') := by rw [hd']; ring
    rw [this]
    exact Nat.mul_mod_right 8 _
  have hm2_mod8 : m ^ 2 % 8 = 5 := by omega
  have hcases : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
      m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
  have hsq_mod : m ^ 2 % 8 = (m % 8) ^ 2 % 8 := Nat.pow_mod m 2 8
  rw [hsq_mod] at hm2_mod8
  rcases hcases with h | h | h | h | h | h | h | h <;> rw [h] at hm2_mod8 <;> norm_num at hm2_mod8

/-! ## Section 4: Unconditional Prime Infinitude in Every Admissible Residue Class (Theorem 3) -/

/-- Helper: given `k, t` with `D = (4k-1)t - k^2 > 0` odd and coprime to `M_odd`,
and `r + (4k - 1) ≡ 0 (mod 8)`, there are infinitely many primes `p ≡ r (mod M)`
of the form `P_2(k, t, C)`. -/
private theorem p2_inf_primes_from_witness {M r k t : ℕ}
    (hM : 0 < M) (hcop_rM : Nat.Coprime r M)
    (hk : 1 ≤ k) (hD_lt : k ^ 2 < (4 * k - 1) * t)
    (hD_odd : ((4 * k - 1) * t - k ^ 2) % 2 = 1)
    (hD_cop_Modd : Nat.Coprime ((4 * k - 1) * t - k ^ 2) (M / 2 ^ (M.factorization 2)))
    (hrF8 : (r + (4 * k - 1)) % 8 = 0) (N : ℕ) :
    ∃ p, N < p ∧ Nat.Prime p ∧ p ≡ r [MOD M] ∧
      ∃ C : ℕ, 1 ≤ C ∧ p = P2 k t C ∧ HasErdosStraus p := by
  set F := 4 * k - 1
  set D := F * t - k ^ 2
  have hD_pos : 0 < D := Nat.sub_pos_of_lt hD_lt
  set e := M.factorization 2
  set M_odd := M / 2 ^ e
  have hM_eq : M = 2 ^ e * M_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd M 2)).symm
  have hM_odd_pos : 0 < M_odd := by
    rcases Nat.eq_zero_or_pos M_odd with h0 | hpos
    · rw [h0, mul_zero] at hM_eq; omega
    · exact hpos
  set L := 2 ^ (e - 3) * M_odd
  have hL_pos : 0 < L := by positivity
  have hM_dvd_8L : M ∣ 8 * L := by
    rw [hM_eq]
    have hpow : 2 ^ e ∣ 8 * 2 ^ (e - 3) := by
      have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [h8, ← pow_add]
      exact Nat.pow_dvd_pow 2 (by omega)
    rcases hpow with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    dsimp [L]
    calc 8 * (2 ^ (e - 3) * M_odd) = (8 * 2 ^ (e - 3)) * M_odd := by ring
      _ = (2 ^ e * q) * M_odd := by rw [hq]
      _ = 2 ^ e * M_odd * q := by ring
  have hD_cop_L : Nat.Coprime D L := by
    refine Nat.Coprime.mul_right ?_ hD_cop_Modd
    exact (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hD_odd)).pow_right (e - 3)
  let R := (r + F) / 8
  have h8R : 8 * R = r + F := by omega
  have hbez : ∃ C0 : ℕ, 1 ≤ C0 ∧ D * C0 ≡ R [MOD L] := by
    let u := (D : ZMod L)
    have hu : IsUnit u := (ZMod.isUnit_iff_coprime D L).mpr hD_cop_L
    let invD := ((hu.unit⁻¹ : (ZMod L)ˣ) : ZMod L)
    let c := (invD * (R : ZMod L)).val
    refine ⟨c + L, by omega, ?_⟩
    have : NeZero L := ⟨by omega⟩
    have hmod : ((D * (c + L) : ℕ) : ZMod L) = ((R : ℕ) : ZMod L) := by
      push_cast
      rw [ZMod.natCast_self, add_zero]
      have hc : (c : ZMod L) = invD * (R : ZMod L) := ZMod.natCast_zmod_val _
      rw [hc, ← mul_assoc]
      have hinv : (D : ZMod L) * invD = 1 := hu.mul_val_inv
      rw [hinv, one_mul]
    exact (ZMod.natCast_eq_natCast_iff' _ _ L).mp hmod
  rcases hbez with ⟨C0, hC0_pos, hC0_mod⟩
  -- Positivity of base = 8 * D * C0 - F
  have hbase_pos : F < 8 * D * C0 := by
    have h4k : 1 ≤ 4 * k := by omega
    have hDZ : (0 : ℤ) < (4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2 := by
      have h1 : (k : ℤ) ^ 2 < ((4 * k - 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hD_lt
      rw [Nat.cast_sub h4k] at h1
      push_cast at h1
      linarith
    have hZ := p2_pos_int (k := k) (t := t) (C := C0) (by exact_mod_cast hk) (by exact_mod_cast hC0_pos) hDZ
    have hD_cast : (D : ℤ) = (4 * (k : ℤ) - 1) * t - (k : ℤ) ^ 2 := by
      dsimp [D, F]
      rw [Nat.cast_sub (le_of_lt hD_lt), Nat.cast_mul, Nat.cast_sub h4k]
      push_cast; ring
    have hF_cast : (F : ℤ) = 4 * (k : ℤ) - 1 := by
      dsimp [F]; rw [Nat.cast_sub h4k]; push_cast; ring
    have : (F : ℤ) < 8 * (D : ℤ) * (C0 : ℤ) := by
      rw [hD_cast, hF_cast]; linarith
    exact_mod_cast this
  set base := 8 * D * C0 - F
  set step := 8 * D * L
  have hstep_pos : 0 < step := by positivity
  -- Verify base ≡ r [MOD 8 * L] and hence [MOD M]
  have hbase_mod8L : base ≡ r [MOD 8 * L] := by
    have h1 : 8 * (D * C0) ≡ 8 * R [MOD 8 * L] := Nat.ModEq.mul_left' 8 hC0_mod
    rw [h8R] at h1
    have h2 : base + F = 8 * (D * C0) := by
      have hmul : 8 * D * C0 = 8 * (D * C0) := by ring
      dsimp [base]
      omega
    rw [← h2] at h1
    exact Nat.ModEq.add_right_cancel' F h1
  have hbase_modM : base ≡ r [MOD M] := hbase_mod8L.of_dvd hM_dvd_8L
  -- Verify gcd(D, F) = 1
  have hcop_DF : Nat.Coprime D F := by
    refine Nat.coprime_of_dvd' ?_
    intro q _hq hqD hqF
    have h4k : 1 ≤ 4 * k := by omega
    have hFE : (4 * (k : ℤ) - 1) * (16 * (t : ℤ) - 4 * (k : ℤ) - 1) =
        16 * ((4 * (k : ℤ) - 1) * (t : ℤ) - (k : ℤ) ^ 2) + 1 := by ring
    have hFZ : (F : ℤ) = 4 * (k : ℤ) - 1 := by
      dsimp [F]; rw [Nat.cast_sub h4k]; push_cast; ring
    have hDZ : (D : ℤ) = (4 * (k : ℤ) - 1) * (t : ℤ) - (k : ℤ) ^ 2 := by
      dsimp [D, F]
      rw [Nat.cast_sub (le_of_lt hD_lt), Nat.cast_mul, Nat.cast_sub h4k]
      push_cast; ring
    have hqFZ : (q : ℤ) ∣ (4 * (k : ℤ) - 1) := by rw [← hFZ]; exact_mod_cast hqF
    have hqDZ : (q : ℤ) ∣ ((4 * (k : ℤ) - 1) * (t : ℤ) - (k : ℤ) ^ 2) := by
      rw [← hDZ]; exact_mod_cast hqD
    have h1 : (q : ℤ) ∣ 16 * ((4 * (k : ℤ) - 1) * (t : ℤ) - (k : ℤ) ^ 2) + 1 := by
      rw [← hFE]; exact dvd_mul_of_dvd_left hqFZ _
    have h2 : (q : ℤ) ∣ 16 * ((4 * (k : ℤ) - 1) * (t : ℤ) - (k : ℤ) ^ 2) :=
      dvd_mul_of_dvd_right hqDZ 16
    have h3 : (q : ℤ) ∣ 1 := (Int.dvd_add_right h2).mp h1
    exact_mod_cast h3
  -- Verify gcd(base, step) = 1
  have hcop_bs : Nat.Coprime base step := by
    refine Nat.coprime_of_dvd' ?_
    intro q hq hqb hqs
    have hq_or : q ∣ 8 * D ∨ q ∣ L := hq.dvd_mul.mp hqs
    rcases hq_or with hq8D | hqL
    · have hqF : q ∣ F := by
        have h1 : q ∣ 8 * D * C0 := dvd_mul_of_dvd_left hq8D C0
        have h2 : base + F = 8 * D * C0 := by dsimp [base]; omega
        rw [← h2] at h1
        exact (Nat.dvd_add_right hqb).mp h1
      rcases hq.dvd_mul.mp hq8D with hq8 | hqD
      · have hq2 : q = 2 := by
          have := hq.dvd_of_dvd_pow (show q ∣ 2 ^ 3 by exact hq8)
          exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this
        subst hq2
        have : F % 2 = 1 := by dsimp [F]; omega
        omega
      · have hgcd : q ∣ Nat.gcd D F := Nat.dvd_gcd hqD hqF
        rwa [hcop_DF] at hgcd
    · have hqM : q ∣ M := by
        rw [hM_eq]
        rcases hq.dvd_mul.mp hqL with hq2e | hqModd
        · have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
            (hq.dvd_of_dvd_pow hq2e)
          subst hq2
          have he_pos : 1 ≤ e := by
            by_contra he0
            have : e - 3 = 0 := by omega
            rw [this, pow_zero] at hq2e
            omega
          exact dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) M_odd
        · exact dvd_mul_of_dvd_right hqModd (2 ^ e)
      have hqr : q ∣ r := by
        have hmodq : base ≡ r [MOD q] := hbase_modM.of_dvd hqM
        exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [← hmodq]; exact Nat.dvd_iff_mod_eq_zero.mp hqb)
      have hgcd : q ∣ Nat.gcd r M := Nat.dvd_gcd hqr hqM
      rwa [hcop_rM] at hgcd
  -- Apply Mathlib's Dirichlet's theorem on primes in arithmetic progressions
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max N base) hstep_pos.ne' hcop_bs
  have hp_gt_N : N < p := lt_of_le_of_lt (le_max_left N base) hp_gt
  have hp_gt_base : base < p := lt_of_le_of_lt (le_max_right N base) hp_gt
  have hstep_dvd : step ∣ p - base := (Nat.modEq_iff_dvd' (le_of_lt hp_gt_base)).mp hp_mod.symm
  rcases hstep_dvd with ⟨j, hj⟩
  have hp_eq : p = P2 k t (C0 + L * j) := by
    unfold P2
    change p = 8 * (C0 + L * j) * D - F
    have h1 : p = base + step * j := by omega
    have h2 : base + F = 8 * D * C0 := by dsimp [base]; omega
    have h3 : 8 * (C0 + L * j) * D = 8 * D * C0 + step * j := by dsimp [step]; ring
    omega
  have hp_modM : p ≡ r [MOD M] := by
    have hM_dvd_step : M ∣ step := dvd_trans hM_dvd_8L ⟨D, by dsimp [step]; ring⟩
    exact (hp_mod.of_dvd hM_dvd_step).trans hbase_modM
  have hES : HasErdosStraus p := by
    rw [hp_eq]
    exact (p2_es hk (by omega) hD_lt).1
  exact ⟨p, hp_gt_N, hp_prime, hp_modM, C0 + L * j, by omega, hp_eq, hES⟩

/-- **Theorem 3(2) (Unconstrained `P_2^+` Universal `1 (mod 8)` Prime Infinitude):**
For **every** `M ≥ 1` and **every** coprime `r ≡ 1 (mod 8)`, the unconstrained cubic polynomial
`P_2^+(m, s, C)` contains infinitely many primes `p ≡ r (mod M)` (with explicit witness `m = M_odd, s = 2`). -/
theorem p2_plus_infinitely_many_primes (M : ℕ) (hM : 0 < M) (r : ℕ)
    (hr8 : r % 8 = 1) (hcop : Nat.Coprime r M) (N : ℕ) :
    ∃ p, N < p ∧ Nat.Prime p ∧ p ≡ r [MOD M] ∧
      ∃ m s C : ℕ, 1 ≤ m ∧ 1 ≤ C ∧ p = P2Plus m s C ∧ HasErdosStraus p := by
  set e := M.factorization 2
  set M_odd := M / 2 ^ e
  have hM_eq : M = 2 ^ e * M_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd M 2)).symm
  have hM_odd_pos : 1 ≤ M_odd := by
    rcases Nat.eq_zero_or_pos M_odd with h0 | hpos
    · rw [h0, mul_zero] at hM_eq; omega
    · exact hpos
  have hM_odd_odd : M_odd % 2 = 1 := by
    have hnot2 : ¬ (2 ∣ M_odd) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
    omega
  set k := 2 * M_odd
  set t := M_odd + 2
  have hD_lt : k ^ 2 < (4 * k - 1) * t := p2_plus_D_lt (s := 2) hM_odd_pos
  have hD_val : (4 * k - 1) * t - k ^ 2 = 4 * M_odd ^ 2 + 15 * M_odd - 2 := by
    have h4k : 1 ≤ 4 * k := by dsimp [k]; omega
    have h2le : 2 ≤ 4 * M_odd ^ 2 + 15 * M_odd := by nlinarith
    zify [h4k, le_of_lt hD_lt, h2le]
    dsimp [k, t]
    ring
  have hD_odd : ((4 * k - 1) * t - k ^ 2) % 2 = 1 := by
    rw [hD_val]
    have : 2 ≤ 4 * M_odd ^ 2 + 15 * M_odd := by nlinarith
    omega
  have hD_cop : Nat.Coprime ((4 * k - 1) * t - k ^ 2) M_odd := by
    rw [hD_val]
    refine Nat.coprime_of_dvd' ?_
    intro q hq hqD hqM
    have h1 : q ∣ 4 * M_odd ^ 2 + 15 * M_odd := by
      have : 4 * M_odd ^ 2 + 15 * M_odd = M_odd * (4 * M_odd + 15) := by ring
      rw [this]; exact dvd_mul_of_dvd_left hqM _
    have h2 : q ∣ 2 := by
      have hle : 2 ≤ 4 * M_odd ^ 2 + 15 * M_odd := by nlinarith
      have hsum : (4 * M_odd ^ 2 + 15 * M_odd - 2) + 2 = 4 * M_odd ^ 2 + 15 * M_odd := by omega
      rw [← hsum] at h1
      exact (Nat.dvd_add_right hqD).mp h1
    have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
    subst hq2; omega
  have hrF8 : (r + (4 * k - 1)) % 8 = 0 := by dsimp [k]; omega
  obtain ⟨p, hpN, hpp, hpm, C, hC, hpeq, hES⟩ :=
    p2_inf_primes_from_witness hM hcop (by dsimp [k]; omega) hD_lt hD_odd hD_cop hrF8 N
  refine ⟨p, hpN, hpp, hpm, M_odd, 2, C, hM_odd_pos, hC, ?_, hES⟩
  rw [hpeq, p2_plus_eq_p2 hM_odd_pos]

/-- **Theorem 3(1) (`P_2` Universal `1 (mod 4)` Prime Infinitude):**
For **every** `M ≥ 1` and **every** coprime `r ≡ 1 (mod 4)`, `P_2(k, t, C)` contains
infinitely many primes `p ≡ r (mod M)`. -/
theorem p2_infinitely_many_primes (M : ℕ) (hM : 0 < M) (r : ℕ)
    (hr4 : r % 4 = 1) (hcop : Nat.Coprime r M) (N : ℕ) :
    ∃ p, N < p ∧ Nat.Prime p ∧ p ≡ r [MOD M] ∧
      ∃ k t C : ℕ, 1 ≤ k ∧ 1 ≤ C ∧ k ^ 2 < (4 * k - 1) * t ∧
        p = P2 k t C ∧ HasErdosStraus p := by
  have h8 : r % 8 = 1 ∨ r % 8 = 5 := by omega
  rcases h8 with hr1 | hr5
  · obtain ⟨p, hpN, hpp, hpm, m, s, C, hm, hC, hpeq, hES⟩ :=
      p2_plus_infinitely_many_primes M hM r hr1 hcop N
    rw [p2_plus_eq_p2 hm] at hpeq
    exact ⟨p, hpN, hpp, hpm, 2 * m, m + s, C, by omega, hC, p2_plus_D_lt hm, hpeq, hES⟩
  · set e := M.factorization 2
    set M_odd := M / 2 ^ e
    have hM_eq : M = 2 ^ e * M_odd := (Nat.mul_div_cancel' (Nat.ordProj_dvd M 2)).symm
    have hM_odd_pos : 1 ≤ M_odd := by
      rcases Nat.eq_zero_or_pos M_odd with h0 | hpos
      · rw [h0, mul_zero] at hM_eq; omega
      · exact hpos
    have hM_odd_odd : M_odd % 2 = 1 := by
      have hnot2 : ¬ (2 ∣ M_odd) := Nat.not_dvd_ordCompl Nat.prime_two (by omega)
      omega
    set k := M_odd
    set t := M_odd + 1
    have hD_lt : k ^ 2 < (4 * k - 1) * t := by
      have h4k : 1 ≤ 4 * k := by dsimp [k]; omega
      zify [h4k]
      dsimp [k, t]
      nlinarith
    have hD_val : (4 * k - 1) * t - k ^ 2 = 3 * M_odd ^ 2 + 3 * M_odd - 1 := by
      have h4k : 1 ≤ 4 * k := by dsimp [k]; omega
      have h1le : 1 ≤ 3 * M_odd ^ 2 + 3 * M_odd := by nlinarith
      zify [h4k, le_of_lt hD_lt, h1le]
      dsimp [k, t]
      ring
    have hD_odd : ((4 * k - 1) * t - k ^ 2) % 2 = 1 := by
      rw [hD_val]
      have heven : 2 ∣ 3 * M_odd ^ 2 + 3 * M_odd := by
        have : 3 * M_odd ^ 2 + 3 * M_odd = 3 * (M_odd * (M_odd + 1)) := by ring
        rw [this]
        have : 2 ∣ M_odd + 1 := by omega
        exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right this M_odd) 3
      have hpos : 1 ≤ 3 * M_odd ^ 2 + 3 * M_odd := by nlinarith
      omega
    have hD_cop : Nat.Coprime ((4 * k - 1) * t - k ^ 2) M_odd := by
      rw [hD_val]
      refine Nat.coprime_of_dvd' ?_
      intro q _hq hqD hqM
      have h1 : q ∣ 3 * M_odd ^ 2 + 3 * M_odd := by
        have : 3 * M_odd ^ 2 + 3 * M_odd = M_odd * (3 * M_odd + 3) := by ring
        rw [this]; exact dvd_mul_of_dvd_left hqM _
      have hle : 1 ≤ 3 * M_odd ^ 2 + 3 * M_odd := by nlinarith
      have hsum : (3 * M_odd ^ 2 + 3 * M_odd - 1) + 1 = 3 * M_odd ^ 2 + 3 * M_odd := by omega
      rw [← hsum] at h1
      exact (Nat.dvd_add_right hqD).mp h1
    have hrF8 : (r + (4 * k - 1)) % 8 = 0 := by dsimp [k]; omega
    obtain ⟨p, hpN, hpp, hpm, C, hC, hpeq, hES⟩ :=
      p2_inf_primes_from_witness hM hcop hM_odd_pos hD_lt hD_odd hD_cop hrF8 N
    exact ⟨p, hpN, hpp, hpm, k, t, C, hM_odd_pos, hC, hD_lt, hpeq, hES⟩

/-! ## Section 5: Strict Separation from Ghermoul `p_2` (`B = 1`) and All 14 Wild Primes -/

/-- Structurally recursive binary-tree checker on `[lo, lo + 2^k)` (depth `k`, kernel-reducible). -/
private def allPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, P => P lo
  | k + 1, lo, P => allPow2 k lo P && allPow2 k (lo + 2 ^ k) P

private theorem allPow2_spec {k lo : ℕ} {P : ℕ → Bool} (hall : allPow2 k lo P = true) :
    ∀ n, lo ≤ n → n < lo + 2 ^ k → P n = true := by
  induction k generalizing lo with
  | zero =>
    intro n hlo hhi
    have : n = lo := by omega
    rw [this]
    exact hall
  | succ k ih =>
    intro n hlo hhi
    simp only [allPow2, Bool.and_eq_true] at hall
    by_cases hn : n < lo + 2 ^ k
    · exact ih hall.1 n hlo hn
    · exact ih hall.2 n (by omega) (by rw [pow_succ] at hhi; omega)

/-- **Theorem 2c(1):** `n = 2929 = 29 · 101` lies in `P_2` (`B = 2`), satisfies Erdős–Straus,
and has **no** representation in Ghermoul's `p_2` / Bello-Hernández's `P` (`B = 1`). -/
theorem n2929_in_p2_and_not_ghermoul_p2 :
    P2 2 53 1 = 2929 ∧ HasErdosStraus 2929 ∧
      ∀ C x y : ℕ, 1 ≤ C → 1 ≤ x → 1 ≤ y →
        4 * C * (4 * x * y - x - y) ≠ 2929 + (4 * x - 1) := by
  refine ⟨by decide, ?_, ?_⟩
  · have h := (p2_es (k := 2) (t := 53) (C := 1) (by omega) (by omega) (by omega)).1
    have h2 : P2 2 53 1 = 2929 := by decide
    rwa [h2] at h
  · intro C x y hC hx hy heq
    have h4x : 1 ≤ 4 * x := by omega
    have h4y : 1 ≤ 4 * y := by omega
    have hC4y : 1 ≤ C * (4 * y - 1) := by
      have : 3 ≤ 4 * y - 1 := by omega
      nlinarith
    have hxy_le : x + y ≤ 4 * x * y := by nlinarith
    have hfac : (4 * x - 1) * (C * (4 * y - 1) - 1) = 2929 + C := by
      have heqZ : 4 * (C : ℤ) * (4 * (x : ℤ) * y - x - y) = 2929 + (4 * (x : ℤ) - 1) := by
        have h1 : ((4 * C * (4 * x * y - x - y) : ℕ) : ℤ) = ((2929 + (4 * x - 1) : ℕ) : ℤ) := by
          exact_mod_cast heq
        have h2 : ((4 * x * y - x - y : ℕ) : ℤ) = 4 * (x : ℤ) * y - x - y := by
          rw [Nat.sub_sub, Nat.cast_sub hxy_le]
          push_cast; ring
        rw [Nat.cast_mul, h2, Nat.cast_add, Nat.cast_sub h4x] at h1
        push_cast at h1
        linarith
      zify [h4x, h4y, hC4y]
      linarith
    have hC_le : C ≤ 366 := by
      have hA : 3 ≤ 4 * x - 1 := by omega
      have hB : 3 * C - 1 ≤ C * (4 * y - 1) - 1 := by
        have : 3 ≤ 4 * y - 1 := by omega
        have : 3 * C ≤ C * (4 * y - 1) := by nlinarith
        omega
      have hmul : 3 * (3 * C - 1) ≤ (4 * x - 1) * (C * (4 * y - 1) - 1) :=
        Nat.mul_le_mul hA hB
      rw [hfac] at hmul
      omega
    have hsplit : x ≤ 14 ∨ (C ≤ 19 ∧ y ≤ 14) := by
      by_cases hA57 : 4 * x - 1 ≤ 57
      · left; omega
      · right
        have hB57 : C * (4 * y - 1) - 1 ≤ 57 := by
          by_contra hgt
          have h1 : 58 ≤ 4 * x - 1 := by omega
          have h2 : 58 ≤ C * (4 * y - 1) - 1 := by omega
          have h3 : 58 * 58 ≤ (4 * x - 1) * (C * (4 * y - 1) - 1) := Nat.mul_le_mul h1 h2
          rw [hfac] at h3
          omega
        have hC4y58 : C * (4 * y - 1) ≤ 58 := by omega
        have h3C : 3 * C ≤ 58 := by
          have : 3 ≤ 4 * y - 1 := by omega
          nlinarith
        have h4y58 : 4 * y - 1 ≤ 58 := by nlinarith
        exact ⟨by omega, by omega⟩
    rcases hsplit with hx14 | ⟨hC19, hy14⟩
    · -- Only 512 * 16 checks at structural recursion depth 9 + 4 (kernel `decide`)
      have hcheck1 : allPow2 9 1 (fun c =>
          allPow2 4 1 (fun x0 =>
            let F := 4 * x0 - 1
            !(((2929 + c) % F == 0) &&
              ((((2929 + c) / F + 1) % c == 0) &&
               ((((2929 + c) / F + 1) / c) % 4 == 3))))) = true := by
        decide
      have hc := allPow2_spec hcheck1 C hC (by omega)
      have hx0 := allPow2_spec hc x hx (by omega)
      have hq : (2929 + C) / (4 * x - 1) = C * (4 * y - 1) - 1 := by
        rw [← hfac, Nat.mul_div_cancel_left _ (by omega)]
      have hq1 : (2929 + C) / (4 * x - 1) + 1 = C * (4 * y - 1) := by rw [hq]; omega
      have hm1 : (2929 + C) % (4 * x - 1) = 0 := by
        rw [← hfac]; exact Nat.mul_mod_right (4 * x - 1) _
      have hm2 : ((2929 + C) / (4 * x - 1) + 1) % C = 0 := by
        rw [hq1]; exact Nat.mul_mod_right C (4 * y - 1)
      have hm3 : ((2929 + C) / (4 * x - 1) + 1) / C % 4 = 3 := by
        rw [hq1, Nat.mul_div_cancel_left _ (by omega)]; omega
      simp [hm1, hm2, hm3] at hx0
    · -- Only 32 * 16 checks at structural recursion depth 5 + 4 (kernel `decide`)
      have hcheck2 : allPow2 5 1 (fun c =>
          allPow2 4 1 (fun y0 =>
            let B0 := c * (4 * y0 - 1) - 1
            !(((2929 + c) % B0 == 0) && (((2929 + c) / B0) % 4 == 3)))) = true := by
        decide
      have hc := allPow2_spec hcheck2 C hC (by omega)
      have hy0 := allPow2_spec hc y hy (by omega)
      have hBpos : 0 < C * (4 * y - 1) - 1 := by
        have : 3 ≤ 4 * y - 1 := by omega
        have : 3 ≤ C * (4 * y - 1) := by nlinarith
        omega
      have hm1 : (2929 + C) % (C * (4 * y - 1) - 1) = 0 := by
        rw [← hfac]; exact Nat.mul_mod_left (4 * x - 1) _
      have hq : (2929 + C) / (C * (4 * y - 1) - 1) = 4 * x - 1 := by
        rw [← hfac, Nat.mul_div_cancel _ hBpos]
      have hm2 : (2929 + C) / (C * (4 * y - 1) - 1) % 4 = 3 := by rw [hq]; omega
      simp [hm1, hm2] at hy0

/-- Helper to certify a single prime via `fnp_es` with `ε = -1`. -/
private theorem fnp_cert (p B k t C : ℕ)
    (hB : 0 < B) (hC : 0 < C)
    (hF : 1 < 2 * B * k)
    (hD : k ^ 2 < (2 * B * k - 1) * t)
    (hp : 4 * B * C * ((2 * B * k - 1) * t - k ^ 2) - (2 * B * k - 1) = p)
    (hp_pos : 0 < p) : HasErdosStraus p := by
  have h1le : 1 ≤ 2 * B * k := by omega
  have hF_le : 2 * B * k - 1 ≤ 4 * B * C * ((2 * B * k - 1) * t - k ^ 2) := by omega
  have hDZ : (0 : ℤ) < (2 * (B : ℤ) * k + (-1)) * t - (k : ℤ) ^ 2 := by
    have h1 : (k : ℤ) ^ 2 < ((2 * B * k - 1 : ℕ) : ℤ) * (t : ℤ) := by exact_mod_cast hD
    rw [Nat.cast_sub h1le] at h1
    push_cast at h1
    linarith
  have hpZ : 4 * (B : ℤ) * C * ((2 * (B : ℤ) * k + (-1)) * t - (k : ℤ) ^ 2) -
      (2 * (B : ℤ) * k + (-1)) = (p : ℤ) := by
    have h1 : ((4 * B * C * ((2 * B * k - 1) * t - k ^ 2) - (2 * B * k - 1) : ℕ) : ℤ) = (p : ℤ) := by
      exact_mod_cast hp
    simp only [Nat.cast_sub hF_le, Nat.cast_mul, Nat.cast_sub (le_of_lt hD), Nat.cast_sub h1le] at h1
    push_cast at h1
    linarith
  have h := fnp_es (B := B) (k := k) (ε := -1) (t := t) (C := C)
    (by exact_mod_cast hB) (by exact_mod_cast hC) (by norm_num)
    (by
      have : (1 : ℤ) < 2 * (B : ℤ) * k := by exact_mod_cast hF
      linarith)
    hDZ
    (by rw [hpZ]; exact_mod_cast hp_pos)
  rw [hpZ, Int.toNat_natCast] at h
  exact h

/-- **Theorem 2c(2):** All 14 wild primes below `5 × 10^9` (the complete Type II `a = 1`
blind spot of Xu 2026 / Dahan 2026) are covered by `F_NP` with `B ∈ {2, 3, 4}` and `k ≤ 6`. -/
theorem wild_primes_14_covered :
    HasErdosStraus 409 ∧
    HasErdosStraus 577 ∧
    HasErdosStraus 5569 ∧
    HasErdosStraus 9601 ∧
    HasErdosStraus 23929 ∧
    HasErdosStraus 83449 ∧
    HasErdosStraus 102001 ∧
    HasErdosStraus 329617 ∧
    HasErdosStraus 712321 ∧
    HasErdosStraus 1134241 ∧
    HasErdosStraus 1724209 ∧
    HasErdosStraus 1726201 ∧
    HasErdosStraus 5212561 ∧
    HasErdosStraus 8813281 := by
  refine ⟨
    fnp_cert 409     2 2    8     1 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 577     2 2   11     1 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 5569    2 2    3    41 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 9601    2 6   19     3 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 23929   2 2    3   176 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 83449   3 2   49    13 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 102001  2 2   45    41 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 329617  2 4 2748     1 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 712321  2 6 3873     1 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 1134241 2 2  699    29 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 1724209 2 2    9  3653 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 1726201 4 3 1564     3 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 5212561 2 4    3 22468 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega),
    fnp_cert 8813281 2 6  441   109 (by omega) (by omega) (by omega) (by omega) (by norm_num) (by omega)⟩

end ErdosStraus
