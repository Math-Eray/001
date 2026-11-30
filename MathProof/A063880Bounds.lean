import MathProof.A063880
import Mathlib.Algebra.Order.Ring.Pow

/-!
# A063880: defect identity and a Nielsen-type product lemma

* `ratio_mul_one_sub` : `r(p,e)(1 - 1/p) = (1 - 1/p^(e+1))(1 - 1/(p^e+1))`.
* `defect_identity`   : `p/(p-1) = r(p,e) (1 + (p+1)/(p^(e+1) - 1))`.
* `prod_lemma`        : if `∏(1 - 1/x_i) ≤ a/b < ∏_{i ≠ j}(1 - 1/x_i)` for every `j`, then
                        `a ∏ x_i < (r(a+1))^(2^r)` (a simple variant of Nielsen's Lemma 1).
-/

namespace OeisA63880

open scoped ArithmeticFunction.sigma

section Defect

theorem ratio_mul_one_sub {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratio p e * (1 - 1 / (p : ℚ)) =
      (1 - 1 / (p : ℚ) ^ (e + 1)) * (1 - 1 / ((p : ℚ) ^ e + 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [ratio_val hp]
  have : (p : ℚ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Defect identity.** -/
theorem defect_identity {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p : ℚ) / (p - 1) = ratio p e * (1 + (p + 1) / ((p : ℚ) ^ (e + 1) - 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have h1 : (1 : ℚ) < (p : ℚ) ^ (e + 1) := one_lt_pow₀ hp1 (by omega)
  rw [ratio_val hp]
  have : (p : ℚ) - 1 ≠ 0 := by linarith
  have : (p : ℚ) ^ (e + 1) - 1 ≠ 0 := by linarith
  field_simp
  ring

end Defect

section ProdLemma

variable {ι : Type*} [DecidableEq ι]

/-- **Product lemma** (a Nielsen-type bound). -/
theorem prod_lemma (x : ι → ℕ) :
    ∀ (s : Finset ι), s.Nonempty → ∀ a b : ℕ, (∀ i ∈ s, 2 ≤ x i) → 0 < a → 0 < b →
      (∏ i ∈ s, (1 - 1 / (x i : ℚ))) ≤ (a : ℚ) / b →
      (∀ j ∈ s, (a : ℚ) / b < ∏ i ∈ s.erase j, (1 - 1 / (x i : ℚ))) →
      a * ∏ i ∈ s, x i < (s.card * (a + 1)) ^ (2 ^ s.card) := by
  intro s
  induction s using Finset.induction_on_min_value x with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert m t hmt hmin ih =>
    intro _ a b hx ha hb hle hlt
    have hxm : 2 ≤ x m := hx m (Finset.mem_insert_self m t)
    have hxm' : (2 : ℚ) ≤ x m := by exact_mod_cast hxm
    set n := (insert m t).card with hn
    have hcard : n = t.card + 1 := Finset.card_insert_of_notMem hmt
    -- `a/b < 1`
    have hab1 : (a : ℚ) / b < 1 := by
      have := hlt m (Finset.mem_insert_self m t)
      refine lt_of_lt_of_le this ?_
      apply Finset.prod_le_one
      · intro i hi
        have : (2 : ℚ) ≤ x i := by exact_mod_cast hx i (Finset.mem_of_mem_erase hi)
        have : 1 / (x i : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · intro i hi
        have : (0 : ℚ) < 1 / (x i : ℚ) := by
          have : (2 : ℚ) ≤ x i := by exact_mod_cast hx i (Finset.mem_of_mem_erase hi)
          positivity
        linarith
    have hba : a + 1 ≤ b := by
      have hb' : (0 : ℚ) < b := by exact_mod_cast hb
      rw [div_lt_one hb'] at hab1
      exact_mod_cast hab1
    -- `x m ≤ n (a+1)` via Bernoulli
    have hxm_le : x m ≤ n * (a + 1) := by
      have hpow : (1 - 1 / (x m : ℚ)) ^ n ≤ ∏ i ∈ insert m t, (1 - 1 / (x i : ℚ)) := by
        rw [hn, ← Finset.prod_const]
        apply Finset.prod_le_prod
        · intro i _
          have : 1 / (x m : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith
        · intro i hi
          have hxi : x m ≤ x i := by
            rcases Finset.mem_insert.1 hi with rfl | h
            · exact le_rfl
            · exact hmin i h
          have : (x m : ℚ) ≤ x i := by exact_mod_cast hxi
          have : 1 / (x i : ℚ) ≤ 1 / (x m : ℚ) := one_div_le_one_div_of_le (by linarith) this
          linarith
      have hbern : 1 - n * (1 / (x m : ℚ)) ≤ (1 - 1 / (x m : ℚ)) ^ n := by
        have h := one_add_mul_le_pow (a := -(1 / (x m : ℚ))) (by
          have : 1 / (x m : ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          linarith) n
        simpa [sub_eq_add_neg, mul_neg] using h
      have hab : (a : ℚ) / b ≤ (a : ℚ) / (a + 1) := by
        have : ((a : ℚ) + 1) ≤ b := by exact_mod_cast hba
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) this
      have key : 1 - n * (1 / (x m : ℚ)) ≤ (a : ℚ) / (a + 1) := by linarith
      have hxpos : (0 : ℚ) < x m := by linarith
      have : (1 : ℚ) / (a + 1) ≤ n / x m := by
        have e1 : (a : ℚ) / (a + 1) = 1 - 1 / (a + 1) := by field_simp; ring
        rw [e1] at key
        have : n * (1 / (x m : ℚ)) = n / x m := by ring
        linarith
      rw [div_le_div_iff₀ (by positivity) hxpos] at this
      have : (x m : ℚ) ≤ n * (a + 1) := by linarith
      exact_mod_cast this
    rcases t.eq_empty_or_nonempty with ht | ht
    · subst ht
      have hn1 : n = 1 := by rw [hcard]; simp
      rw [hn1] at hxm_le ⊢
      rw [Finset.prod_insert hmt, Finset.prod_empty, mul_one]
      have : x m ≤ a + 1 := by simpa using hxm_le
      calc a * x m ≤ a * (a + 1) := Nat.mul_le_mul_left a this
        _ < (1 * (a + 1)) ^ (2 ^ 1) := by ring_nf; nlinarith
    · -- remove `m` and apply the induction hypothesis with `a' = a x m`, `b' = b (x m - 1)`
      have hxm1 : (0 : ℚ) < 1 - 1 / (x m : ℚ) := by
        have : 1 / (x m : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hxm'
        linarith
      have hconv : ((a * x m : ℕ) : ℚ) / ((b * (x m - 1) : ℕ) : ℚ) =
          ((a : ℚ) / b) / (1 - 1 / (x m : ℚ)) := by
        have : ((x m - 1 : ℕ) : ℚ) = (x m : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; simp
        push_cast [this]
        have : (x m : ℚ) - 1 ≠ 0 := by linarith
        have : (x m : ℚ) ≠ 0 := by linarith
        have : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
        field_simp
      have hle' : ∏ i ∈ t, (1 - 1 / (x i : ℚ)) ≤
          ((a * x m : ℕ) : ℚ) / ((b * (x m - 1) : ℕ) : ℚ) := by
        rw [hconv, le_div_iff₀ hxm1]
        rw [Finset.prod_insert hmt] at hle
        linarith
      have hlt' : ∀ j ∈ t, ((a * x m : ℕ) : ℚ) / ((b * (x m - 1) : ℕ) : ℚ) <
          ∏ i ∈ t.erase j, (1 - 1 / (x i : ℚ)) := by
        intro j hj
        rw [hconv, div_lt_iff₀ hxm1]
        have hjm : j ≠ m := fun h => hmt (h ▸ hj)
        have h := hlt j (Finset.mem_insert_of_mem hj)
        rw [Finset.erase_insert_of_ne (Ne.symm hjm), Finset.prod_insert
          (fun h => hmt (Finset.mem_of_mem_erase h))] at h
        linarith
      have IH := ih ht (a * x m) (b * (x m - 1)) (fun i hi => hx i (Finset.mem_insert_of_mem hi))
        (Nat.mul_pos ha (by omega)) (Nat.mul_pos hb (by omega)) hle' hlt'
      rw [Finset.prod_insert hmt, ← mul_assoc]
      refine lt_of_lt_of_le IH ?_
      -- `(|t|(a x_m + 1))^(2^|t|) ≤ (n(a+1))^(2^n)` with `n = |t| + 1`
      rw [hcard, pow_succ, pow_mul']
      apply Nat.pow_le_pow_left
      have h1 : a * x m + 1 ≤ (t.card + 1) * (a + 1) ^ 2 := by
        have := Nat.mul_le_mul_left a hxm_le
        rw [hcard] at this
        nlinarith
      calc t.card * (a * x m + 1) ≤ (t.card + 1) * ((t.card + 1) * (a + 1) ^ 2) :=
            Nat.mul_le_mul (by omega) h1
        _ = ((t.card + 1) * (a + 1)) ^ 2 := by ring

end ProdLemma

section RadicalBound

/-- `∏ r(p, v_p(n)) = 2` over the prime factors of a member. -/
theorem prod_ratio_eq_two {n : ℕ} (h : A n) :
    ∏ p ∈ n.primeFactors, ratio p (n.factorization p) = 2 := by
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  have hq : ((∏ p ∈ n.primeFactors, σ 1 (p ^ n.factorization p) : ℕ) : ℚ) =
      2 * ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) := by
    rw [hprod]; push_cast; ring
  unfold ratio
  rw [Finset.prod_div_distrib]
  push_cast at hq
  rw [hq]
  have : ∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p _ => by positivity
  field_simp

/-- **Radical bound** (product form). With `a = 2∏(p-1)` and `k = ω(n)`:
`a · ∏ p^(e+1)(p^e+1) < (2k(a+1))^(2^(2k))`. -/
theorem radical_bound_prod {n : ℕ} (h : A n) :
    (2 * ∏ p ∈ n.primeFactors, (p - 1)) *
        ∏ p ∈ n.primeFactors, (p ^ (n.factorization p + 1) * (p ^ n.factorization p + 1)) <
      (2 * n.primeFactors.card * (2 * ∏ p ∈ n.primeFactors, (p - 1) + 1)) ^
        (2 ^ (2 * n.primeFactors.card)) := by
  set S := n.primeFactors with hS
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let s : Finset (ℕ × Bool) := S ×ˢ {true, false}
  let x : ℕ × Bool → ℕ := fun q =>
    if q.2 then q.1 ^ (n.factorization q.1 + 1) else q.1 ^ n.factorization q.1 + 1
  have hcard : s.card = 2 * S.card := by
    simp [s, Finset.card_product]; ring
  have hprodx : ∏ q ∈ s, x q =
      ∏ p ∈ S, (p ^ (n.factorization p + 1) * (p ^ n.factorization p + 1)) := by
    simp only [s, Finset.prod_product]
    refine Finset.prod_congr rfl fun p _ => ?_
    simp [x]
  have hx2 : ∀ q ∈ s, 2 ≤ x q := by
    intro q hq
    obtain ⟨hp, -⟩ := Finset.mem_product.1 hq
    have h2 := (hprime _ hp).two_le
    by_cases hb : q.2
    · simp only [x, hb, if_true]
      calc 2 ≤ q.1 := h2
        _ ≤ q.1 ^ (n.factorization q.1 + 1) := Nat.le_self_pow (by omega) _
    · have hb' : q.2 = false := by simpa using hb
      simp only [x, hb', Bool.false_eq_true, if_false]
      have : 1 ≤ q.1 ^ n.factorization q.1 := Nat.one_le_pow _ _ (by omega)
      omega
  -- the identity `∏(1 - 1/x) = 2∏(p-1)/∏p`
  have hfac : ∀ p ∈ S, ∏ q ∈ ({true, false} : Finset Bool), (1 - 1 / (x (p, q) : ℚ)) =
      ratio p (n.factorization p) * (1 - 1 / (p : ℚ)) := by
    intro p hp
    rw [ratio_mul_one_sub (hprime p hp)]
    simp [x]
  have hP0 : ∀ p ∈ S, (0 : ℚ) < p := fun p hp => by exact_mod_cast (hprime p hp).pos
  have hid : ∏ q ∈ s, (1 - 1 / (x q : ℚ)) =
      ((2 * ∏ p ∈ S, (p - 1) : ℕ) : ℚ) / ((∏ p ∈ S, p : ℕ) : ℚ) := by
    simp only [s, Finset.prod_product]
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, hS, prod_ratio_eq_two h, ← hS]
    push_cast
    have : ∀ p ∈ S, (1 - 1 / (p : ℚ)) = ((p : ℚ) - 1) / p := fun p hp => by
      have := hP0 p hp; field_simp
    rw [Finset.prod_congr rfl this, Finset.prod_div_distrib]
    have : ∀ p ∈ S, (((p - 1 : ℕ) : ℚ)) = (p : ℚ) - 1 := fun p hp => by
      rw [Nat.cast_sub (hprime p hp).one_le]; simp
    rw [Finset.prod_congr rfl this]
    ring
  have hxpos : ∀ q ∈ s, (0 : ℚ) < 1 - 1 / (x q : ℚ) := fun q hq => by
    have : (2 : ℚ) ≤ x q := by exact_mod_cast hx2 q hq
    have : 1 / (x q : ℚ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hxlt : ∀ q ∈ s, 1 - 1 / (x q : ℚ) < 1 := fun q hq => by
    have : (2 : ℚ) ≤ x q := by exact_mod_cast hx2 q hq
    have : 0 < 1 / (x q : ℚ) := by positivity
    linarith
  have hapos : 0 < 2 * ∏ p ∈ S, (p - 1) :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => by have := (hprime p hp).two_le; omega)
  have hbpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hprime p hp).pos
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · -- `n = 1` is not a member
    exfalso
    have := prod_ratio_eq_two h
    rw [← hS, hSe, Finset.prod_empty] at this
    norm_num at this
  have hsne : s.Nonempty := by
    obtain ⟨p, hp⟩ := hSne
    exact ⟨(p, true), Finset.mem_product.2 ⟨hp, by simp⟩⟩
  have key := prod_lemma x s hsne (2 * ∏ p ∈ S, (p - 1)) (∏ p ∈ S, p) hx2 hapos hbpos
    (le_of_eq hid) (fun j hj => by
      rw [← hid, ← Finset.mul_prod_erase s _ hj]
      have hpos : 0 < ∏ i ∈ s.erase j, (1 - 1 / (x i : ℚ)) :=
        Finset.prod_pos fun i hi => hxpos i (Finset.mem_of_mem_erase hi)
      have := hxlt j hj
      nlinarith)
  rw [hcard, hprodx] at key
  simpa [mul_assoc] using key

/-- **Radical bound.** Every member `n` with `k` distinct prime factors satisfies
`n² < (4k · rad n)^(4^k)`. -/
theorem radical_bound {n : ℕ} (h : A n) :
    n ^ 2 < (4 * n.primeFactors.card * ∏ p ∈ n.primeFactors, p) ^ (4 ^ n.primeFactors.card) := by
  have hn : n ≠ 0 := h.1.ne'
  have key := radical_bound_prod h
  set S := n.primeFactors with hS
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hnprod : ∏ p ∈ S, p ^ n.factorization p = n := by
    have := Nat.factorization_prod_pow_eq_self hn
    simpa [Finsupp.prod, Nat.support_factorization] using this
  have hsq0 : (∏ p ∈ S, p ^ n.factorization p) ^ 2 ≤
      ∏ p ∈ S, (p ^ (n.factorization p + 1) * (p ^ n.factorization p + 1)) := by
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro p hp
    have h2 := (hprime p hp).two_le
    rw [sq, pow_succ]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega)) (by omega)
  have hsq : n ^ 2 ≤ ∏ p ∈ S, (p ^ (n.factorization p + 1) * (p ^ n.factorization p + 1)) := by
    rw [hnprod] at hsq0; exact hsq0
  have ha1 : 1 ≤ 2 * ∏ p ∈ S, (p - 1) :=
    Nat.mul_pos (by norm_num) (Finset.prod_pos fun p hp => by have := (hprime p hp).two_le; omega)
  have hSne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · exfalso
      have := prod_ratio_eq_two h
      rw [← hS, hSe, Finset.prod_empty] at this
      norm_num at this
    · exact hSne
  have hlt : ∏ p ∈ S, (p - 1) < ∏ p ∈ S, p :=
    Finset.prod_lt_prod_of_nonempty (fun p hp => by have := (hprime p hp).two_le; omega)
      (fun p hp => by have := (hprime p hp).two_le; omega) hSne
  have hab : 2 * ∏ p ∈ S, (p - 1) + 1 ≤ 2 * ∏ p ∈ S, p := by omega
  calc n ^ 2 ≤ (2 * ∏ p ∈ S, (p - 1)) *
        ∏ p ∈ S, (p ^ (n.factorization p + 1) * (p ^ n.factorization p + 1)) :=
          le_trans hsq (Nat.le_mul_of_pos_left _ ha1)
    _ < _ := key
    _ ≤ (2 * S.card * (2 * ∏ p ∈ S, p)) ^ (2 ^ (2 * S.card)) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hab) _
    _ = (4 * S.card * ∏ p ∈ S, p) ^ (4 ^ S.card) := by
          rw [pow_mul]; ring_nf

end RadicalBound

end OeisA63880
