import MathProof.A063880Bounds

/-!
# A063880: the non-vanishing tools behind the structure theorem for even cores

For a partition of the odd primes of an even core into `F` (kept exact), `S` (exponent → ∞)
and `L` (prime → ∞), the structure theorem (progress report §17) uses the integer

  `Q = N ∏_F σ(q^e) ∏_S q − (N+3) ∏_F (1+q^e) ∏_S (q−1)`.

This file proves the facts that make `Q ≠ 0`:

* `t1_odd`          : with `F = ∅` and `S ≠ ∅`, `Q` is odd (parity, tool T1).
* `ratio_lt_limit`  : `r(p,e) < p/(p−1)`; so `Q > 0` when `L = ∅` (sign, tool T3).
* `one_lt_ratio`    : `1 < r(p,e)` for `e ≥ 2`; so `Q < 0` when `S = ∅` (sign, tool T2).
* `prod_ratio_lt_limit`, `one_lt_prod_ratio` : the corresponding product statements.
-/

namespace OeisA63880

open scoped ArithmeticFunction.sigma

section Structure

variable {ι : Type*}

/-- **T1 (parity).** If `N` is odd, every `q i` is odd and `S` is nonempty, then
`N ∏ q − (N+3) ∏ (q−1)` is odd; in particular it is nonzero. -/
theorem t1_odd (N : ℤ) (hN : Odd N) (q : ι → ℤ) (S : Finset ι) (hS : S.Nonempty)
    (hq : ∀ i ∈ S, Odd (q i)) :
    Odd (N * ∏ i ∈ S, q i - (N + 3) * ∏ i ∈ S, (q i - 1)) := by
  classical
  have hprod : ∀ T : Finset ι, (∀ i ∈ T, Odd (q i)) → Odd (∏ i ∈ T, q i) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      rw [Finset.prod_insert ha]
      exact (hT a (by simp)).mul (ih (fun i hi => hT i (by simp [hi])))
  have h1 : Odd (N * ∏ i ∈ S, q i) := hN.mul (hprod S hq)
  obtain ⟨j, hj⟩ := hS
  have h2 : Even (∏ i ∈ S, (q i - 1)) := by
    rw [← Finset.mul_prod_erase S _ hj]
    exact ((hq j hj).sub_odd odd_one).mul_right _
  exact h1.sub_even (h2.mul_left _)

/-- `r(p,e) < p/(p−1)` for every prime `p` and every `e`. -/
theorem ratio_lt_limit {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratio p e < (p : ℚ) / (p - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h1 : (1 : ℚ) < (p : ℚ) ^ (e + 1) := one_lt_pow₀ hp1 (by omega)
  have hpos : 0 < ((p : ℚ) + 1) / ((p : ℚ) ^ (e + 1) - 1) := by
    apply div_pos <;> linarith
  rw [defect_identity hp e]
  have := ratio_pos hp.pos e
  nlinarith

/-- `1 < r(p,e)` for every prime `p` and every `e ≥ 2`. -/
theorem one_lt_ratio {p : ℕ} (hp : p.Prime) {e : ℕ} (he : 2 ≤ e) : 1 < ratio p e := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hpe : (p : ℚ) < (p : ℚ) ^ e := by
    calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
      _ < (p : ℚ) ^ e := pow_lt_pow_right₀ hp1 (by omega)
  rw [ratio_val hp, one_lt_div (by positivity)]
  have hpe' : (p : ℚ) ^ (e + 1) = p * (p : ℚ) ^ e := by ring
  nlinarith

/-- Strict product comparison for positive factors over a nonempty finset. -/
theorem prod_lt_prod_pos {f g : ι → ℚ} {s : Finset ι} (hs : s.Nonempty)
    (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hfg a (by simp)
  | cons a s ha hs ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa := hf a (by simp)
    have hga := hfg a (by simp)
    have ih' := ih (fun i hi => hf i (by simp [hi])) (fun i hi => hfg i (by simp [hi]))
    have hfs : 0 < ∏ i ∈ s, f i := Finset.prod_pos (fun i hi => hf i (by simp [hi]))
    calc f a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, f i := by nlinarith
      _ < g a * ∏ i ∈ s, g i := by nlinarith

/-- **T3 (sign).** `∏_S r(q,e) < ∏_S q/(q−1)` for a nonempty set of primes. -/
theorem prod_ratio_lt_limit {q e : ι → ℕ} {S : Finset ι} (hS : S.Nonempty)
    (hq : ∀ i ∈ S, (q i).Prime) :
    ∏ i ∈ S, ratio (q i) (e i) < ∏ i ∈ S, ((q i : ℚ) / (q i - 1)) :=
  prod_lt_prod_pos hS (fun i hi => ratio_pos (hq i hi).pos _)
    (fun i hi => ratio_lt_limit (hq i hi) _)

/-- **T2 (sign).** `1 < ∏_L r(q,e)` for a nonempty set of primes with exponents `≥ 2`. -/
theorem one_lt_prod_ratio {q e : ι → ℕ} {L : Finset ι} (hL : L.Nonempty)
    (hq : ∀ i ∈ L, (q i).Prime) (he : ∀ i ∈ L, 2 ≤ e i) :
    1 < ∏ i ∈ L, ratio (q i) (e i) := by
  have := prod_lt_prod_pos (f := fun _ => (1 : ℚ)) hL (fun _ _ => one_pos)
    (fun i hi => one_lt_ratio (hq i hi) (he i hi))
  simpa using this

end Structure

end OeisA63880
