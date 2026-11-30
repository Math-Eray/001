/-
Partial, machine-checked progress on `OeisA63880.mod_216_of_a` from
google-deepmind/formal-conjectures (`FormalConjectures/OEIS/63880.lean`).

The definitions below are copied verbatim from that file (without the
`FormalConjecturesUtil` category attributes, which this standalone project does not load).

What is proved here (no `sorry`):
* `usigma_mul`               : `usigma` is multiplicative.
* `usigma_prime_pow`         : `usigma (p ^ k) = 1 + p ^ k`.
* `usigma_eq_prod`           : `usigma n = ∏ (1 + p ^ k)` over the factorization.
* `A_iff_prod`               : step 1 of the roadmap, the prime-power equation.
* `not_squarefree_of_A`      : no member of the sequence is squarefree.
* `mod_216_eq_108_iff`       : step 3, `n % 216 = 108 ↔ v₂(n) = 2 ∧ 27 ∣ n`.
* `two_adic_identity`        : the 2-adic identity
  `∑_{p odd, v_p(n) odd} (v₂(v_p(n) + 1) - 1) = 1 + #{p odd : v_p(n) even}` (via LTE).
* `eq_108_of_card_primeFactors_le_two` : a core (every prime at least squared) with at most two
  prime factors is `108`.
* `card_primeFactors_ne_three_of_odd` : no odd core has exactly three prime factors.
* `three_adic_identity` : the 3-adic analogue of `two_adic_identity`.
* `mod_216_iff_exponentPinning` : the open theorem is *equivalent* to `ExponentPinning`
  (step 2), which is the genuinely open part and is NOT proved here.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace OeisA63880

open scoped ArithmeticFunction.sigma

/-- The set of unitary divisors of $n$: divisors $d$ such that $\gcd(d, n/d) = 1$. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ n.divisors | d.Coprime (n / d)}

/-- The sum of unitary divisors of $n$, denoted $\text{usigma}(n)$. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ unitaryDivisors n, d

/-- A number $n$ is in the sequence A063880 if $\sigma(n) = 2 \cdot \text{usigma}(n)$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ σ 1 n = 2 * usigma n

/-- Sanity check that the copied definitions agree with the original file. -/
theorem a_108 : A 108 := by
  refine ⟨by norm_num, ?_⟩
  decide

theorem mem_unitaryDivisors {n d : ℕ} :
    d ∈ unitaryDivisors n ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [unitaryDivisors, and_assoc]

/-- `usigma` is multiplicative: unitary divisors of `a * b` are products of unitary divisors
of `a` and of `b`, via `d ↦ (gcd d a, gcd d b)`. -/
theorem usigma_mul {a b : ℕ} (hab : a.Coprime b) : usigma (a * b) = usigma a * usigma b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [usigma, unitaryDivisors]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp [usigma, unitaryDivisors]
  unfold usigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun x => x.1 * x.2) (fun d => (d.gcd a, d.gcd b)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, mem_unitaryDivisors] at hxy ⊢
    obtain ⟨⟨hx, -, hx'⟩, ⟨hy, -, hy'⟩⟩ := hxy
    refine ⟨mul_dvd_mul hx hy, by positivity, ?_⟩
    rw [← Nat.div_mul_div_comm hx hy]
    have hxb : x.Coprime (b / y) :=
      (hab.coprime_dvd_left hx).coprime_dvd_right (Nat.div_dvd_of_dvd hy)
    have hya : y.Coprime (a / x) :=
      (hab.symm.coprime_dvd_left hy).coprime_dvd_right (Nat.div_dvd_of_dvd hx)
    exact Nat.coprime_mul_iff_left.2 ⟨Nat.Coprime.mul_right hx' hxb, Nat.Coprime.mul_right hya hy'⟩
  · intro d hd
    simp only [Finset.mem_product, mem_unitaryDivisors] at hd ⊢
    obtain ⟨hd, -, hd'⟩ := hd
    have hsplit : d.gcd a * d.gcd b = d := by
      rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left hd]
    have hq : a * b / d = (a / d.gcd a) * (b / d.gcd b) := by
      rw [Nat.div_mul_div_comm (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _), hsplit]
    rw [hq] at hd'
    refine ⟨⟨Nat.gcd_dvd_right _ _, ha.ne', ?_⟩, ⟨Nat.gcd_dvd_right _ _, hb.ne', ?_⟩⟩
    · exact (hd'.coprime_dvd_left (Nat.gcd_dvd_left d a)).coprime_dvd_right (dvd_mul_right _ _)
    · exact (hd'.coprime_dvd_left (Nat.gcd_dvd_left d b)).coprime_dvd_right (dvd_mul_left _ _)
  · rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, mem_unitaryDivisors] at hxy
    obtain ⟨⟨hx, -, -⟩, ⟨hy, -, -⟩⟩ := hxy
    simp only [Prod.mk.injEq]
    constructor
    · rw [Nat.Coprime.gcd_mul_right_cancel x (hab.symm.coprime_dvd_left hy), Nat.gcd_eq_left hx]
    · rw [Nat.Coprime.gcd_mul_left_cancel y (hab.coprime_dvd_left hx), Nat.gcd_eq_left hy]
  · intro d hd
    simp only [mem_unitaryDivisors] at hd
    rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left hd.1]
  · intro x _
    rfl

theorem usigma_one : usigma 1 = 1 := by decide

/-- The only unitary divisors of a prime power `p ^ k` are `1` and `p ^ k`. -/
theorem unitaryDivisors_prime_pow {p k : ℕ} (hp : p.Prime) :
    unitaryDivisors (p ^ k) = {1, p ^ k} := by
  ext d
  simp only [mem_unitaryDivisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd, -, hc⟩
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).1 hd
    rw [Nat.pow_div hi hp.pos] at hc
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    rcases Nat.eq_zero_or_pos (k - i) with h | h
    · right
      congr 1
      omega
    · exfalso
      rw [Nat.coprime_pow_left_iff hi0, Nat.coprime_pow_right_iff h] at hc
      exact hp.one_lt.ne' ((Nat.coprime_self p).1 hc)
  · rintro (rfl | rfl)
    · exact ⟨one_dvd _, (pow_pos hp.pos _).ne', Nat.coprime_one_left _⟩
    · refine ⟨dvd_rfl, (pow_pos hp.pos _).ne', ?_⟩
      rw [Nat.div_self (pow_pos hp.pos _)]
      exact Nat.coprime_one_right _

theorem usigma_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    usigma (p ^ k) = 1 + p ^ k := by
  rw [usigma, unitaryDivisors_prime_pow hp, Finset.sum_pair]
  exact (Nat.one_lt_pow hk.ne' hp.one_lt).ne

/-- Product formula: `usigma n = ∏_{p^k ‖ n} (1 + p ^ k)`. -/
theorem usigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
    usigma n = n.factorization.prod fun p k => 1 + p ^ k := by
  rw [Nat.multiplicative_factorization usigma (fun _ _ h => usigma_mul h) usigma_one hn]
  refine Finsupp.prod_congr fun p hp => ?_
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  exact usigma_prime_pow hp' (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp))

theorem sigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
    σ 1 n = n.factorization.prod fun p k => σ 1 (p ^ k) :=
  ArithmeticFunction.IsMultiplicative.multiplicative_factorization _
    ArithmeticFunction.isMultiplicative_sigma hn

/-- **Step 1.** Membership in the sequence is the prime-power equation
`∏ σ(p^k) = 2 * ∏ (1 + p^k)` over the factorization of `n`. -/
theorem A_iff_prod {n : ℕ} (hn : n ≠ 0) :
    A n ↔ (n.factorization.prod fun p k => σ 1 (p ^ k)) =
      2 * n.factorization.prod fun p k => 1 + p ^ k := by
  rw [A, ← usigma_eq_prod hn, ← sigma_eq_prod hn]
  exact ⟨fun h => h.2, fun h => ⟨Nat.pos_of_ne_zero hn, h⟩⟩

/-- No member of the sequence is squarefree: for squarefree `n`, `σ n = usigma n`. -/
theorem not_squarefree_of_A {n : ℕ} (h : A n) : ¬ Squarefree n := by
  intro hsq
  have hn : n ≠ 0 := h.1.ne'
  have key : σ 1 n = usigma n := by
    rw [sigma_eq_prod hn, usigma_eq_prod hn]
    refine Finsupp.prod_congr fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
    have hk : n.factorization p = 1 :=
      le_antisymm ((Nat.squarefree_iff_factorization_le_one hn).1 hsq p)
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp))
    rw [hk, ArithmeticFunction.sigma_one_apply_prime_pow hp']
    simp [Finset.sum_range_succ, add_comm]
  have hle : n ≤ σ 1 n := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self n hn)
  have := h.2
  omega

/-- **Step 3.** For `n ≠ 0`, `n ≡ 108 (mod 216)` iff `v₂(n) = 2` and `27 ∣ n`. -/
theorem mod_216_eq_108_iff {n : ℕ} (hn : n ≠ 0) :
    n % 216 = 108 ↔ n.factorization 2 = 2 ∧ 27 ∣ n := by
  have h4 : 4 ∣ n ↔ 2 ≤ n.factorization 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.prime_two.pow_dvd_iff_le_factorization hn
  have h8 : 8 ∣ n ↔ 3 ≤ n.factorization 2 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
    exact Nat.prime_two.pow_dvd_iff_le_factorization hn
  constructor
  · intro h
    have a := h4.1 (by omega)
    have b : ¬ 3 ≤ n.factorization 2 := fun h' => by have := h8.2 h'; omega
    exact ⟨by omega, by omega⟩
  · rintro ⟨h2, h27⟩
    have a : 4 ∣ n := h4.2 (by omega)
    have b : ¬ 8 ∣ n := fun h' => by have := h8.1 h'; omega
    omega

/-- **Step 2 (open).** The exponent-pinning statement: every member has `v₂(n) = 2` and
`27 ∣ n`. This is the genuinely open part; it is not proved here. -/
def ExponentPinning : Prop :=
  ∀ n, A n → n.factorization 2 = 2 ∧ 27 ∣ n

/-- The open theorem `mod_216_of_a` is *equivalent* to `ExponentPinning`, so steps 1 and 3
add no hidden difficulty: all of it sits in step 2. -/
theorem mod_216_iff_exponentPinning :
    (∀ n, A n → n % 216 = 108) ↔ ExponentPinning := by
  constructor
  · intro h n hn
    exact (mod_216_eq_108_iff hn.1.ne').1 (h n hn)
  · intro h n hn
    exact (mod_216_eq_108_iff hn.1.ne').2 (h n hn)

/-- `mod_216_of_a`, conditional on the open step 2. -/
theorem mod_216_of_a_of_exponentPinning (hpin : ExponentPinning) {n : ℕ} (h : A n) :
    n % 216 = 108 :=
  mod_216_iff_exponentPinning.2 hpin n h

/-! ### The 2-adic identity

Comparing 2-adic valuations of both sides of `∏ σ(p^e) = 2 ∏ (1 + p^e)` gives, via LTE,
`∑_{p odd, e odd} (v₂(e+1) - 1) = 1 + #{p odd : e even}`. -/

section TwoAdic

/-- Geometric sum for prime powers: `σ(p^k) * (p - 1) + 1 = p^(k+1)`. -/
theorem sigma_prime_pow_mul_sub_one_add_one {p : ℕ} (hp : p.Prime) (k : ℕ) :
    σ 1 (p ^ k) * (p - 1) + 1 = p ^ (k + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  simp only [Nat.add_sub_cancel]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    calc (∑ i ∈ Finset.range (k + 1), (q + 1) ^ i + (q + 1) ^ (k + 1)) * q + 1
        = ((∑ i ∈ Finset.range (k + 1), (q + 1) ^ i) * q + 1) + (q + 1) ^ (k + 1) * q := by ring
      _ = (q + 1) ^ (k + 1) + (q + 1) ^ (k + 1) * q := by rw [ih]
      _ = (q + 1) ^ (k + 1 + 1) := by ring

/-- For odd `p`, `σ(p^k)` is a sum of `k + 1` odd terms. -/
theorem sigma_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    σ 1 (p ^ k) % 2 = (k + 1) % 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hodd, one_pow]
    omega

theorem padicValNat_two_of_mod_two {m : ℕ} (hm : m % 2 = 1) : padicValNat 2 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

/-- For odd `p` and odd `e`: `v₂(σ(p^e)) + 1 = v₂(p + 1) + v₂(e + 1)` (LTE). -/
theorem padicValNat_sigma_of_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Odd e) :
    padicValNat 2 (σ 1 (p ^ e)) + 1 = padicValNat 2 (p + 1) + padicValNat 2 (e + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := hp.odd_of_ne_two hp2; grind
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  have hgeom := sigma_prime_pow_mul_sub_one_add_one hp e
  have hσ : σ 1 (p ^ e) ≠ 0 := by
    intro h0; rw [h0] at hgeom; have := Nat.one_lt_pow (by omega : e + 1 ≠ 0) hp.one_lt; omega
  have hmul : padicValNat 2 (p ^ (e + 1) - 1) = padicValNat 2 (σ 1 (p ^ e)) + padicValNat 2 (p - 1) := by
    rw [← padicValNat.mul hσ (by omega)]
    congr 1
    omega
  have hlte := padicValNat.pow_two_sub_one (x := p) (n := e + 1) hp.one_lt (by omega)
    (by omega) (he.add_one)
  omega

/-- For odd `p` and odd `e`: `v₂(1 + p^e) = v₂(p + 1)`. -/
theorem padicValNat_one_add_pow_of_odd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Odd e) :
    padicValNat 2 (1 + p ^ e) = padicValNat 2 (p + 1) := by
  have hp3 : 3 ≤ p := by have := hp.two_le; have := hp.odd_of_ne_two hp2; grind
  have hodd : p % 2 = 1 := Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
  obtain ⟨j, rfl⟩ := he
  -- `p^e - 1 = σ(p^(e-1)) * (p - 1)` with `σ(p^(e-1))` odd, so `v₂(p^e - 1) = v₂(p - 1)`.
  have hgeom := sigma_prime_pow_mul_sub_one_add_one hp (2 * j)
  have hpar := sigma_prime_pow_mod_two hp hp2 (2 * j)
  have hσ0 : padicValNat 2 (σ 1 (p ^ (2 * j))) = 0 := padicValNat_two_of_mod_two (by omega)
  have hσ : σ 1 (p ^ (2 * j)) ≠ 0 := by omega
  have hminus : padicValNat 2 (p ^ (2 * j + 1) - 1) = padicValNat 2 (p - 1) := by
    rw [show p ^ (2 * j + 1) - 1 = σ 1 (p ^ (2 * j)) * (p - 1) by omega,
      padicValNat.mul hσ (by omega), hσ0, zero_add]
  -- LTE on `p^(2e) - 1 = (p^e + 1)(p^e - 1)`.
  set x := p ^ (2 * j + 1) with hx
  have hx1 : 1 < x := Nat.one_lt_pow (by omega) hp.one_lt
  have hlte := padicValNat.pow_two_sub_one (x := p) (n := 2 * (2 * j + 1)) hp.one_lt (by omega)
    (by omega) (even_two_mul _)
  have h2e : padicValNat 2 (2 * (2 * j + 1)) = 1 := by
    rw [padicValNat.mul (by norm_num) (by omega), padicValNat_self,
      padicValNat_two_of_mod_two (by omega)]
  have hsplit : p ^ (2 * (2 * j + 1)) - 1 = (1 + x) * (x - 1) := by
    obtain ⟨y, hy⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
    rw [pow_mul', ← hx, sq, hy, Nat.add_sub_cancel,
      show (y + 1) * (y + 1) = (1 + (y + 1)) * y + 1 by ring, Nat.add_sub_cancel]
  rw [hsplit, padicValNat.mul (by omega) (by omega), hminus] at hlte
  omega

/-- For odd `p` and even `e`: `v₂(1 + p^e) = 1`, since an odd square is `1 mod 4`. -/
theorem padicValNat_one_add_pow_of_even {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : Even e) :
    padicValNat 2 (1 + p ^ e) = 1 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, ht⟩ := (hp.odd_of_ne_two hp2).pow (n := m)
  have h : 1 + p ^ (m + m) = 2 * (2 * (t * t + t) + 1) := by
    rw [pow_add, ht]; ring
  rw [h, padicValNat.mul (by norm_num) (by omega), padicValNat_self]
  generalize t * t + t = s
  rw [padicValNat_two_of_mod_two (by omega)]

theorem padicValNat_sigma_two_pow (e : ℕ) : padicValNat 2 (σ 1 (2 ^ e)) = 0 := by
  have := sigma_prime_pow_mul_sub_one_add_one Nat.prime_two e
  rw [pow_succ] at this
  have := Nat.one_le_two_pow (n := e)
  exact padicValNat_two_of_mod_two (by omega)

theorem padicValNat_one_add_two_pow {e : ℕ} (he : 0 < e) : padicValNat 2 (1 + 2 ^ e) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [pow_succ]
  exact padicValNat_two_of_mod_two (by omega)

/-- The local 2-adic defect `v₂(σ(p^e)) - v₂(1 + p^e)` of a prime power, `e > 0`. -/
theorem padicValNat_sigma_sub_one_add_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (padicValNat 2 (σ 1 (p ^ e)) : ℤ) - padicValNat 2 (1 + p ^ e) =
      if p = 2 then 0 else if Even e then -1 else (padicValNat 2 (e + 1) : ℤ) - 1 := by
  split_ifs with h2 hev
  · subst h2
    rw [padicValNat_sigma_two_pow, padicValNat_one_add_two_pow he]
    simp
  · rw [padicValNat_one_add_pow_of_even hp h2 hev]
    have := sigma_prime_pow_mod_two hp h2 e
    obtain ⟨m, rfl⟩ := hev
    rw [padicValNat_two_of_mod_two (by omega)]
    simp
  · have he' : Odd e := Nat.not_even_iff_odd.1 hev
    have h1 := padicValNat_sigma_of_odd hp h2 he'
    have h3 := padicValNat_one_add_pow_of_odd hp h2 he'
    omega

/-- **The 2-adic identity.** For every member `n` of the sequence,
`∑_{p odd, e = v_p(n) odd} (v₂(e + 1) - 1) = 1 + #{p odd ∣ n : v_p(n) even}`. -/
theorem two_adic_identity {n : ℕ} (h : A n) :
    (∑ p ∈ n.primeFactors with p ≠ 2 ∧ Odd (n.factorization p),
        ((padicValNat 2 (n.factorization p + 1) : ℤ) - 1)) =
      1 + ((n.primeFactors.filter fun p => p ≠ 2 ∧ Even (n.factorization p)).card : ℤ) := by
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  set S := n.primeFactors
  have hS : ∀ p ∈ S, p.Prime ∧ 0 < n.factorization p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)⟩
  have hv : ∀ g : ℕ → ℕ, (∀ p ∈ S, g p ≠ 0) →
      padicValNat 2 (∏ p ∈ S, g p) = ∑ p ∈ S, padicValNat 2 (g p) := by
    intro g hg
    rw [← Nat.factorization_def _ Nat.prime_two, Nat.factorization_prod hg,
      Finset.sum_apply']
    exact Finset.sum_congr rfl fun p _ => Nat.factorization_def _ Nat.prime_two
  have hσ0 : ∀ p ∈ S, σ 1 (p ^ n.factorization p) ≠ 0 := fun p hp h0 => by
    have hg := sigma_prime_pow_mul_sub_one_add_one (hS p hp).1 (n.factorization p)
    rw [h0, zero_mul, zero_add] at hg
    have := Nat.one_lt_pow (by omega : n.factorization p + 1 ≠ 0) (hS p hp).1.one_lt
    omega
  have hu0 : ∀ p ∈ S, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hval := congrArg (padicValNat 2) hprod
  rw [hv _ hσ0, padicValNat.mul (by norm_num) (Finset.prod_ne_zero_iff.2 hu0),
    padicValNat_self, hv _ hu0] at hval
  have hsum : ∑ p ∈ S, ((padicValNat 2 (σ 1 (p ^ n.factorization p)) : ℤ) -
      padicValNat 2 (1 + p ^ n.factorization p)) = 1 := by
    rw [Finset.sum_sub_distrib]
    have := congrArg (fun m : ℕ => (m : ℤ)) hval
    simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_one] at this
    linarith
  rw [Finset.sum_congr rfl fun p hp =>
    padicValNat_sigma_sub_one_add_pow (hS p hp).1 (hS p hp).2] at hsum
  rw [Finset.sum_filter, Finset.card_filter]
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have key : ∀ p ∈ S,
      (if p ≠ 2 ∧ Odd (n.factorization p) then (padicValNat 2 (n.factorization p + 1) : ℤ) - 1
        else 0) =
      (if p = 2 then 0 else if Even (n.factorization p) then -1
        else (padicValNat 2 (n.factorization p + 1) : ℤ) - 1) +
      (if p ≠ 2 ∧ Even (n.factorization p) then 1 else 0) := by
    intro p _
    by_cases h2 : p = 2
    · simp [h2]
    · by_cases hev : Even (n.factorization p)
      · have : ¬ Odd (n.factorization p) := Nat.not_odd_iff_even.2 hev
        simp [h2, hev, this]
      · have : Odd (n.factorization p) := Nat.not_even_iff_odd.1 hev
        simp [h2, hev, this]
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, hsum]

end TwoAdic

/-! ### Cores with at most two primes

If every prime of `n` occurs at least squared and `n` has at most two prime factors, then
`n = 108`. Size bounds kill two odd primes; for `2^a q^b`, reducing mod `q` gives `q ∣ 3`,
and then `3^b (2^(a+1) - 7) = 3 (2^(a+1) + 1)` forces `a = 2`, `b = 3`. -/

section TwoPrimes

/-- No prime power is in the sequence: `σ(p^a) ≠ 2 (1 + p^a)`. -/
theorem sigma_prime_pow_ne_two_mul {p a : ℕ} (hp : p.Prime) :
    σ 1 (p ^ a) ≠ 2 * (1 + p ^ a) := by
  intro h
  have hg := sigma_prime_pow_mul_sub_one_add_one hp a
  rw [h, pow_succ] at hg
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.one_lt; omega⟩
  have hq : 1 ≤ q := by have := hp.one_lt; omega
  simp only [Nat.add_sub_cancel] at hg
  nlinarith

/-- `σ(p^a) (p - 1) < p (1 + p^a)`, i.e. `σ(p^a) / (1 + p^a) < p / (p - 1)`. -/
theorem sigma_prime_pow_mul_lt {p a : ℕ} (hp : p.Prime) :
    σ 1 (p ^ a) * (p - 1) < p * (1 + p ^ a) := by
  have hg := sigma_prime_pow_mul_sub_one_add_one hp a
  rw [pow_succ] at hg
  have : p ^ a * p = p * p ^ a := mul_comm _ _
  have := hp.pos
  nlinarith

/-- Two odd primes `3 ≤ p`, `4 ≤ q` cannot form a core: the product of ratios is `< 2`. -/
theorem sigma_mul_sigma_lt_of_odd {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp3 : 3 ≤ p) (hq4 : 4 ≤ q) :
    σ 1 (p ^ a) * σ 1 (q ^ b) < 2 * ((1 + p ^ a) * (1 + q ^ b)) := by
  have h1 := sigma_prime_pow_mul_lt hp (a := a)
  have h2 := sigma_prime_pow_mul_lt hq (a := b)
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1 h2
  set A := σ 1 ((s + 1) ^ a)
  set B := σ 1 ((t + 1) ^ b)
  set X := 1 + (s + 1) ^ a
  set Y := 1 + (t + 1) ^ b
  have h3 : A * s * (B * t) < (s + 1) * X * ((t + 1) * Y) := Nat.mul_lt_mul'' h1 h2
  have h4 : (s + 1) * (t + 1) ≤ 2 * (s * t) := by nlinarith
  have h5 : (A * B) * (s * t) < (2 * (X * Y)) * (s * t) := by
    calc (A * B) * (s * t) = A * s * (B * t) := by ring
      _ < (s + 1) * X * ((t + 1) * Y) := h3
      _ = ((s + 1) * (t + 1)) * (X * Y) := by ring
      _ ≤ (2 * (s * t)) * (X * Y) := Nat.mul_le_mul_right _ h4
      _ = (2 * (X * Y)) * (s * t) := by ring
  exact Nat.lt_of_mul_lt_mul_right h5

/-- The case `2^a q^b`: it is a core only for `a = 2`, `q = 3`, `b = 3`. -/
theorem two_pow_mul_prime_pow_core {q a b : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : σ 1 (2 ^ a) * σ 1 (q ^ b) = 2 * ((1 + 2 ^ a) * (1 + q ^ b))) :
    a = 2 ∧ q = 3 ∧ b = 3 := by
  have e1 := sigma_prime_pow_mul_sub_one_add_one Nat.prime_two a
  have e2 := sigma_prime_pow_mul_sub_one_add_one hq b
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by have := hq.one_lt; omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at e1 e2
  generalize σ 1 (2 ^ a) = S₂ at e1 h
  generalize σ 1 ((t + 1) ^ (b' + 1)) = S at e2 h
  rw [show (2 : ℕ) - 1 = 1 from rfl, mul_one, pow_succ] at e1
  rw [pow_succ, pow_succ] at e2
  rw [pow_succ] at h
  set X := 2 ^ a with hX
  set Y' := (t + 1) ^ b' with hY'
  -- Reducing modulo `q = t + 1` gives `q ∣ 3`.
  have hdvd : ((t + 1 : ℕ) : ℤ) ∣ 3 := by
    refine ⟨-(2 * (X : ℤ) - 1) * ((Y' : ℤ) * (t + 1)) +
      2 * (1 + X) * (1 + (Y' : ℤ) * (t + 1)) - 2 * (1 + X) * Y', ?_⟩
    have e1' : (S₂ : ℤ) = 2 * X - 1 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) e1; push_cast at this; linarith
    have e2' : (S : ℤ) * t + 1 = (Y' : ℤ) * (t + 1) * (t + 1) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) e2; push_cast at this; linarith
    have h' : (S₂ : ℤ) * S = 2 * ((1 + X) * (1 + (Y' : ℤ) * (t + 1))) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h; push_cast at this; linarith
    rw [e1'] at h'
    push_cast
    linear_combination (t : ℤ) * h' - (2 * (X : ℤ) - 1) * e2'
  have hq3 : t + 1 = 3 := by
    have h3 : t + 1 ∣ 3 := by exact_mod_cast hdvd
    rcases (Nat.dvd_prime Nat.prime_three).1 h3 with h1 | h1
    · exact absurd h1 hq.one_lt.ne'
    · exact h1
  obtain rfl : t = 2 := by omega
  -- Now `Y (2X - 7) = 3 (2X + 1)` with `Y = 3^b ≥ 9`, `X = 2^a ≥ 4`.
  have hX4 : 4 ≤ X := by
    rw [hX]; calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have hY3 : 3 ≤ Y' := by
    rw [hY']; calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have key : (Y' : ℤ) * 3 * (2 * X - 7) = 3 * (2 * X + 1) := by
    have e1' : (S₂ : ℤ) = 2 * X - 1 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) e1; push_cast at this; linarith
    have e2' : (S : ℤ) * 2 + 1 = (Y' : ℤ) * 3 * 3 := by
      have := congrArg (fun m : ℕ => (m : ℤ)) e2; push_cast at this; linarith
    have h' : (S₂ : ℤ) * S = 2 * ((1 + X) * (1 + (Y' : ℤ) * 3)) := by
      have := congrArg (fun m : ℕ => (m : ℤ)) h; push_cast at this; linarith
    rw [e1'] at h'
    linear_combination 2 * h' - (2 * (X : ℤ) - 1) * e2'
  have hX8 : X < 8 := by
    by_contra hc
    have : (8 : ℤ) ≤ X := by exact_mod_cast not_lt.1 hc
    have : (3 : ℤ) ≤ Y' := by exact_mod_cast hY3
    nlinarith
  have ha2 : a = 2 := by
    have : 2 ^ a < 2 ^ 3 := by
      calc 2 ^ a = X := hX.symm
        _ < 8 := hX8
        _ = 2 ^ 3 := by norm_num
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  subst ha2
  have hXv : X = 4 := by rw [hX]; norm_num
  rw [hXv] at key
  have hYv : Y' = 9 := by push_cast at key; omega
  have hb' : b' = 2 := by
    have h9 : (2 + 1) ^ b' = 9 := by rw [← hY']; exact hYv
    have h32 : 3 ^ b' = 3 ^ 2 := by norm_num at h9 ⊢; exact h9
    exact Nat.pow_right_injective (by norm_num : 2 ≤ 3) h32
  exact ⟨rfl, rfl, by omega⟩

/-- **Two-prime cores.** If `p ≠ q` are primes, `a, b ≥ 2`, and `p^a q^b` satisfies the
prime-power equation, then `{p^a, q^b} = {2^2, 3^3}`. -/
theorem two_prime_core {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : σ 1 (p ^ a) * σ 1 (q ^ b) = 2 * ((1 + p ^ a) * (1 + q ^ b))) :
    (p = 2 ∧ a = 2 ∧ q = 3 ∧ b = 3) ∨ (p = 3 ∧ a = 3 ∧ q = 2 ∧ b = 2) := by
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨h1, h2, h3⟩ := two_pow_mul_prime_pow_core hq (Ne.symm hpq) ha hb h
    exact Or.inl ⟨rfl, h1, h2, h3⟩
  by_cases hq2 : q = 2
  · subst hq2
    have h' : σ 1 (2 ^ b) * σ 1 (p ^ a) = 2 * ((1 + 2 ^ b) * (1 + p ^ a)) := by
      rw [mul_comm, h]; ring
    obtain ⟨h1, h2, h3⟩ := two_pow_mul_prime_pow_core hp hp2 hb ha h'
    exact Or.inr ⟨h2, h3, rfl, h1⟩
  exfalso
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases Nat.lt_or_gt_of_ne hpq with hlt | hlt
  · exact (sigma_mul_sigma_lt_of_odd hp hq hp3 (by omega)).ne h
  · have := sigma_mul_sigma_lt_of_odd hq hp hq3 (by omega) (a := b) (b := a)
    exact this.ne (by rw [mul_comm, h]; ring)

/-- **The only core with at most two prime factors is `108`.** If `n` is in the sequence,
every prime of `n` occurs at least squared, and `n` has at most two prime factors, then
`n = 108`. -/
theorem eq_108_of_card_primeFactors_le_two {n : ℕ} (h : A n)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) (hcard : n.primeFactors.card ≤ 2) :
    n = 108 := by
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  have hself := Nat.prod_factorization_pow_eq_self hn
  simp only [Finsupp.prod, Nat.support_factorization] at hself
  rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.1 h0] at hprod
    simp at hprod
  · obtain ⟨p, hS⟩ := Finset.card_eq_one.1 h1
    rw [hS, Finset.prod_singleton, Finset.prod_singleton] at hprod
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hS]; simp)
    exact absurd hprod (sigma_prime_pow_ne_two_mul hp)
  · obtain ⟨p, q, hpq, hS⟩ := Finset.card_eq_two.1 h2
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hS]; simp)
    have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hS]; simp)
    have ha := hpow p (by rw [hS]; simp)
    have hb := hpow q (by rw [hS]; simp)
    rw [hS, Finset.prod_pair hpq, Finset.prod_pair hpq] at hprod
    rw [hS, Finset.prod_pair hpq] at hself
    rcases two_prime_core hp hq hpq ha hb hprod with ⟨rfl, ha', rfl, hb'⟩ | ⟨rfl, ha', rfl, hb'⟩
    · rw [← hself, ha', hb']; norm_num
    · rw [← hself, ha', hb']; norm_num

end TwoPrimes

/-! ### Cores with three odd primes

There is no core consisting of exactly three odd primes. Write
`ratio p e = σ(p^e) / (1 + p^e)`, so that a core is a product of ratios equal to `2`.
Since `ratio p e = p/(p-1) - (p+1)/((p-1)(p^e+1))`, the ratio is monotone in `e` with
supremum `p/(p-1)`. Size alone forces the primes to be `(3, 5, s)` with `s ∈ {7, 11, 13}`, and
for each of these a short case split on the exponents leaves an inequality between explicit
rationals. -/

section OddThreePrimes

/-- The local ratio `σ(p^e) / (1 + p^e)`. -/
def ratio (p e : ℕ) : ℚ := (σ 1 (p ^ e) : ℚ) / (1 + (p : ℚ) ^ e)

theorem ratio_eq {p e : ℕ} (hp : p.Prime) :
    ratio p e = (p : ℚ) / (p - 1) - (p + 1) / ((p - 1) * ((p : ℚ) ^ e + 1)) := by
  have h := sigma_prime_pow_mul_sub_one_add_one hp e
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hcast : (σ 1 (p ^ e) : ℚ) * ((p : ℚ) - 1) + 1 = (p : ℚ) ^ (e + 1) := by
    have := congrArg (Nat.cast : ℕ → ℚ) h
    push_cast [Nat.cast_sub hp.one_lt.le] at this
    exact this
  have hpe : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have hne1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hs : (σ 1 (p ^ e) : ℚ) = ((p : ℚ) ^ (e + 1) - 1) / (p - 1) := by
    rw [eq_div_iff hne1]; linarith
  unfold ratio
  rw [hs]
  have hne2 : (1 : ℚ) + (p : ℚ) ^ e ≠ 0 := by linarith
  have hne3 : (p : ℚ) ^ e + 1 ≠ 0 := by linarith
  field_simp
  ring

theorem ratio_mono {p e e' : ℕ} (hp : p.Prime) (h : e ≤ e') : ratio p e ≤ ratio p e' := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [ratio_eq hp, ratio_eq hp]
  have hpow : (p : ℚ) ^ e ≤ (p : ℚ) ^ e' := pow_le_pow_right₀ hp1.le h
  have h0 : (0 : ℚ) < (p - 1) * ((p : ℚ) ^ e + 1) := by
    have : (0 : ℚ) < (p : ℚ) ^ e := by positivity
    have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
    positivity
  gcongr

theorem ratio_lt {p e : ℕ} (hp : p.Prime) : ratio p e < (p : ℚ) / (p - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  rw [ratio_eq hp]
  have : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  have : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  have : (0 : ℚ) < (p + 1) / ((p - 1) * ((p : ℚ) ^ e + 1)) := by positivity
  linarith

theorem ratio_pos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < ratio p e := by
  unfold ratio
  have : 0 < σ 1 (p ^ e) := by
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.sum_pos (fun i hi => Nat.pos_of_mem_divisors hi)
      ⟨1, Nat.one_mem_divisors.2 (pow_pos hp e).ne'⟩
  positivity

/-- `p/(p-1)` is antitone in `p`. -/
theorem div_sub_one_le {p P : ℕ} (hP : 2 ≤ P) (h : P ≤ p) :
    (p : ℚ) / (p - 1) ≤ (P : ℚ) / (P - 1) := by
  have h1 : (2 : ℚ) ≤ P := by exact_mod_cast hP
  have h2 : (P : ℚ) ≤ p := by exact_mod_cast h
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem mul3_lt {u v w U V W : ℚ} (hu0 : 0 < u) (hv0 : 0 ≤ v) (hw0 : 0 ≤ w)
    (hu : u ≤ U) (hv : v ≤ V) (hw : w < W) (hV : 0 < V) :
    u * v * w < U * V * W := by
  have hU : 0 < U := hu0.trans_le hu
  calc u * v * w ≤ U * V * w := by gcongr
    _ < U * V * W := by gcongr

theorem mul3_le {u v w U V W : ℚ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hu : U ≤ u) (hv : V ≤ v) (hw : W ≤ w) : U * V * W ≤ u * v * w :=
  mul_le_mul (mul_le_mul hu hv hV (hU.trans hu)) hw hW
    (mul_nonneg (hU.trans hu) (hV.trans hv))

/-- The prime-power equation for three prime powers, as an equation between ratios. -/
theorem ratio_mul_ratio_mul_ratio {p q s a b c : ℕ}
    (h : σ 1 (p ^ a) * σ 1 (q ^ b) * σ 1 (s ^ c) =
      2 * ((1 + p ^ a) * (1 + q ^ b) * (1 + s ^ c))) :
    ratio p a * ratio q b * ratio s c = 2 := by
  have := congrArg (Nat.cast : ℕ → ℚ) h
  push_cast at this
  unfold ratio
  have h1 : (0 : ℚ) < 1 + (p : ℚ) ^ a := by positivity
  have h2 : (0 : ℚ) < 1 + (q : ℚ) ^ b := by positivity
  have h3 : (0 : ℚ) < 1 + (s : ℚ) ^ c := by positivity
  field_simp
  linarith

/-- Size bounds: three odd primes forming a core must be `3 < 5 < s` with `s ∈ {7, 11, 13}`. -/
theorem odd_three_primes {p q s a b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hs : s.Prime)
    (hp3 : 3 ≤ p) (hpq : p < q) (hqs : q < s)
    (h : ratio p a * ratio q b * ratio s c = 2) :
    p = 3 ∧ q = 5 ∧ (s = 7 ∨ s = 11 ∨ s = 13) := by
  have u0 := ratio_pos hp.pos a
  have v0 := (ratio_pos hq.pos b).le
  have w0 := (ratio_pos hs.pos c).le
  have hu := ratio_lt hp (e := a)
  have hv := ratio_lt hq (e := b)
  have hw := ratio_lt hs (e := c)
  -- `q ≥ 7` forces `s ≥ 11`
  have s11 : 7 ≤ q → 11 ≤ s := fun hq7 => by
    by_contra hlt
    interval_cases s <;> first | omega | (norm_num at hs)
  have key : ∀ P Q S : ℕ, 2 ≤ P → 2 ≤ Q → 2 ≤ S → P ≤ p → Q ≤ q → S ≤ s →
      (P : ℚ) / (P - 1) * ((Q : ℚ) / (Q - 1)) * ((S : ℚ) / (S - 1)) ≤ 2 → False := by
    intro P Q S hP hQ hS hPp hQq hSs hle
    have := mul3_lt u0 v0 w0 (hu.le.trans (div_sub_one_le hP hPp))
      (hv.le.trans (div_sub_one_le hQ hQq)) (hw.trans_le (div_sub_one_le hS hSs))
      (by have : (2 : ℚ) ≤ Q := by exact_mod_cast hQ
          exact div_pos (by linarith) (by linarith))
    linarith
  by_cases hp5 : 5 ≤ p
  · exfalso
    have hq7 : 7 ≤ q := by
      by_contra hlt; interval_cases q <;> first | omega | (norm_num at hq)
    exact key 5 7 11 (by norm_num) (by norm_num) (by norm_num) hp5 hq7 (s11 hq7) (by norm_num)
  have hp3' : p = 3 := by interval_cases p <;> first | rfl | (exfalso; norm_num at hp)
  subst hp3'
  by_cases hq7 : 7 ≤ q
  · exfalso
    exact key 3 7 11 (by norm_num) (by norm_num) (by norm_num) le_rfl hq7 (s11 hq7) (by norm_num)
  have hq5 : q = 5 := by interval_cases q <;> first | rfl | (exfalso; norm_num at hq)
  subst hq5
  refine ⟨rfl, rfl, ?_⟩
  by_cases hs17 : 17 ≤ s
  · exfalso
    exact key 3 5 17 (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hs17 (by norm_num)
  interval_cases s <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) |
    (exfalso; norm_num at hs)

/-- Values of the ratio used below. -/
theorem ratio_val {p e : ℕ} (hp : p.Prime) :
    ratio p e = ((p : ℚ) ^ (e + 1) - 1) / ((p - 1) * ((p : ℚ) ^ e + 1)) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [ratio_eq hp]
  have hne1 : (p : ℚ) - 1 ≠ 0 := by linarith
  have hne3 : (p : ℚ) ^ e + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- No core of the form `3^a 5^b s^c` with `s ∈ {7, 11, 13}`. -/
theorem not_core_three_five {s a b c : ℕ} (hs : s = 7 ∨ s = 11 ∨ s = 13)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (h : ratio 3 a * ratio 5 b * ratio s c = 2) : False := by
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have v3 : ∀ e, ratio 3 e = ((3 : ℚ) ^ (e + 1) - 1) / (2 * ((3 : ℚ) ^ e + 1)) := fun e => by
    rw [ratio_val p3]; norm_num
  have v5 : ∀ e, ratio 5 e = ((5 : ℚ) ^ (e + 1) - 1) / (4 * ((5 : ℚ) ^ e + 1)) := fun e => by
    rw [ratio_val p5]; norm_num
  have u0 := ratio_pos (by norm_num : 0 < 3) a
  have v0 := (ratio_pos (by norm_num : 0 < 5) b).le
  have w0 := (ratio_pos (by rcases hs with rfl | rfl | rfl <;> norm_num : 0 < s) c).le
  have hu := ratio_lt p3 (e := a)
  have hv := ratio_lt p5 (e := b)
  norm_num at hu hv
  have hu2 := ratio_mono p3 ha
  have hv2 := ratio_mono p5 hb
  rw [v3] at hu2; rw [v5] at hv2
  norm_num at hu2 hv2
  -- lower and upper bound helpers
  have lo : ∀ {U V W : ℚ}, 0 ≤ U → 0 ≤ V → 0 ≤ W → U ≤ ratio 3 a → V ≤ ratio 5 b →
      W ≤ ratio s c → 2 < U * V * W → False := fun hU hV hW h1 h2 h3 hlt => by
    have := mul3_le hU hV hW h1 h2 h3; linarith
  have up : ∀ {U V W : ℚ}, ratio 3 a ≤ U → ratio 5 b ≤ V → ratio s c < W → 0 < V →
      U * V * W ≤ 2 → False := fun h1 h2 h3 hV hle => by
    have := mul3_lt u0 v0 w0 h1 h2 h3 hV; linarith
  rcases hs with rfl | rfl | rfl
  · -- s = 7
    have p7 : Nat.Prime 7 := by norm_num
    have hw := ratio_lt p7 (e := c); norm_num at hw
    have hw2 := ratio_mono p7 hc; rw [ratio_val p7] at hw2; norm_num at hw2
    rcases (by omega : a = 2 ∨ a = 3 ∨ 4 ≤ a) with rfl | rfl | ha4
    · exact up (U := 13/10) (V := 5/4) (W := 7/6) (by rw [v3]; norm_num) hv.le hw (by norm_num)
        (by norm_num)
    · rcases (by omega : b = 2 ∨ 3 ≤ b) with rfl | hb3
      · exact up (U := 10/7) (V := 31/26) (W := 7/6) (by rw [v3]; norm_num)
          (by rw [v5]; norm_num) hw (by norm_num) (by norm_num)
      · have := ratio_mono p5 hb3; rw [v5] at this; norm_num at this
        exact lo (U := 10/7) (V := 26/21) (W := 57/50) (by norm_num) (by norm_num) (by norm_num)
          (by rw [v3]; norm_num) this hw2 (by norm_num)
    · have := ratio_mono p3 ha4; rw [v3] at this; norm_num at this
      exact lo (U := 121/82) (V := 31/26) (W := 57/50) (by norm_num) (by norm_num) (by norm_num)
        this hv2 hw2 (by norm_num)
  · -- s = 11
    have p11 : Nat.Prime 11 := by norm_num
    have hw := ratio_lt p11 (e := c); norm_num at hw
    have hw2 := ratio_mono p11 hc; rw [ratio_val p11] at hw2; norm_num at hw2
    rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | rfl | ha5
    · exact up (U := 13/10) (V := 5/4) (W := 11/10) (by rw [v3]; norm_num) hv.le hw
        (by norm_num) (by norm_num)
    · exact up (U := 10/7) (V := 5/4) (W := 11/10) (by rw [v3]; norm_num) hv.le hw
        (by norm_num) (by norm_num)
    · rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | hb4
      · exact up (U := 121/82) (V := 31/26) (W := 11/10) (by rw [v3]; norm_num)
          (by rw [v5]; norm_num) hw (by norm_num) (by norm_num)
      · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
        · rw [v3, v5, ratio_val p11] at h; norm_num at h
        · have := ratio_mono p11 hc3; rw [ratio_val p11] at this; norm_num at this
          exact lo (U := 121/82) (V := 26/21) (W := 122/111) (by norm_num) (by norm_num)
            (by norm_num) (by rw [v3]; norm_num) (by rw [v5]; norm_num) this (by norm_num)
      · have := ratio_mono p5 hb4; rw [v5] at this; norm_num at this
        exact lo (U := 121/82) (V := 781/626) (W := 133/122) (by norm_num) (by norm_num)
          (by norm_num) (by rw [v3]; norm_num) this hw2 (by norm_num)
    · have h5 := ratio_mono p3 ha5; rw [v3] at h5; norm_num at h5
      rcases (by omega : b = 2 ∨ 3 ≤ b) with rfl | hb3
      · exact up (U := 3/2) (V := 31/26) (W := 11/10) hu.le (by rw [v5]; norm_num) hw
          (by norm_num) (by norm_num)
      · have := ratio_mono p5 hb3; rw [v5] at this; norm_num at this
        exact lo (U := 91/61) (V := 26/21) (W := 133/122) (by norm_num) (by norm_num)
          (by norm_num) h5 this hw2 (by norm_num)
  · -- s = 13
    have p13 : Nat.Prime 13 := by norm_num
    have hw := ratio_lt p13 (e := c); norm_num at hw
    have hw2 := ratio_mono p13 hc; rw [ratio_val p13] at hw2; norm_num at hw2
    rcases (by omega : a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a) with rfl | rfl | rfl | rfl | ha6
    · exact up (U := 13/10) (V := 5/4) (W := 13/12) (by rw [v3]; norm_num) hv.le hw
        (by norm_num) (by norm_num)
    · exact up (U := 10/7) (V := 5/4) (W := 13/12) (by rw [v3]; norm_num) hv.le hw
        (by norm_num) (by norm_num)
    · exact up (U := 121/82) (V := 5/4) (W := 13/12) (by rw [v3]; norm_num) hv.le hw
        (by norm_num) (by norm_num)
    · rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | hb4
      · exact up (U := 91/61) (V := 31/26) (W := 13/12) (by rw [v3]; norm_num)
          (by rw [v5]; norm_num) hw (by norm_num) (by norm_num)
      · rcases (by omega : c = 2 ∨ c = 3 ∨ 4 ≤ c) with rfl | rfl | hc4
        · rw [v3, v5, ratio_val p13] at h; norm_num at h
        · rw [v3, v5, ratio_val p13] at h; norm_num at h
        · have := ratio_mono p13 hc4; rw [ratio_val p13] at this; norm_num at this
          exact lo (U := 91/61) (V := 26/21) (W := 30941/28562) (by norm_num) (by norm_num)
            (by norm_num) (by rw [v3]; norm_num) (by rw [v5]; norm_num) this (by norm_num)
      · have := ratio_mono p5 hb4; rw [v5] at this; norm_num at this
        exact lo (U := 91/61) (V := 781/626) (W := 183/170) (by norm_num) (by norm_num)
          (by norm_num) (by rw [v3]; norm_num) this hw2 (by norm_num)
    · have h6 := ratio_mono p3 ha6; rw [v3] at h6; norm_num at h6
      rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | hb4
      · exact up (U := 3/2) (V := 31/26) (W := 13/12) hu.le (by rw [v5]; norm_num) hw
          (by norm_num) (by norm_num)
      · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
        · exact up (U := 3/2) (V := 26/21) (W := 183/170 + 1/10^9) hu.le
            (by rw [v5]; norm_num) (by rw [ratio_val p13]; norm_num) (by norm_num) (by norm_num)
        · have := ratio_mono p13 hc3; rw [ratio_val p13] at this; norm_num at this
          exact lo (U := 1093/730) (V := 26/21) (W := 170/157) (by norm_num) (by norm_num)
            (by norm_num) h6 (by rw [v5]; norm_num) this (by norm_num)
      · have := ratio_mono p5 hb4; rw [v5] at this; norm_num at this
        exact lo (U := 1093/730) (V := 781/626) (W := 183/170) (by norm_num) (by norm_num)
          (by norm_num) h6 this hw2 (by norm_num)

/-- Three odd primes `p < q < s` never form a core. -/
theorem not_core_of_three_odd_primes {p q s a b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s.Prime) (hp3 : 3 ≤ p) (hpq : p < q) (hqs : q < s)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (h : ratio p a * ratio q b * ratio s c = 2) :
    False := by
  obtain ⟨rfl, rfl, hs'⟩ := odd_three_primes hp hq hs hp3 hpq hqs h
  exact not_core_three_five hs' ha hb hc h

/-- **No odd core has exactly three prime factors.** If `n` is odd and in the sequence, and
every prime of `n` occurs at least squared, then `n` does not have exactly three prime
factors. -/
theorem card_primeFactors_ne_three_of_odd {n : ℕ} (h : A n) (hodd : Odd n)
    (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) : n.primeFactors.card ≠ 3 := by
  intro hcard
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.1 hcard
  have mem : ∀ t ∈ ({x, y, z} : Finset ℕ), t ∈ n.primeFactors := fun t ht => hS ▸ ht
  have pr : ∀ t ∈ ({x, y, z} : Finset ℕ), t.Prime := fun t ht =>
    Nat.prime_of_mem_primeFactors (mem t ht)
  have ge3 : ∀ t ∈ ({x, y, z} : Finset ℕ), 3 ≤ t := fun t ht => by
    have htp := pr t ht
    have h2 : t ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 (Nat.dvd_of_mem_primeFactors (mem 2 ht)))
    have := htp.two_le
    omega
  have px := pr x (by simp); have py := pr y (by simp); have pz := pr z (by simp)
  have x3 := ge3 x (by simp); have y3 := ge3 y (by simp); have z3 := ge3 z (by simp)
  have ex := hpow x (mem x (by simp)); have ey := hpow y (mem y (by simp))
  have ez := hpow z (mem z (by simp))
  have hx : x ∉ ({y, z} : Finset ℕ) := by simp [hxy, hxz]
  rw [hS, Finset.prod_insert hx, Finset.prod_pair hyz, Finset.prod_insert hx,
    Finset.prod_pair hyz] at hprod
  have hr : ratio x (n.factorization x) * ratio y (n.factorization y) *
      ratio z (n.factorization z) = 2 := by
    apply ratio_mul_ratio_mul_ratio
    rw [mul_assoc, hprod]
    ring
  set a := n.factorization x
  set b := n.factorization y
  set c := n.factorization z
  rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
  all_goals first
    | exact not_core_of_three_odd_primes px py pz x3 (by omega) (by omega) ex ey ez
        (by linear_combination hr)
    | exact not_core_of_three_odd_primes px pz py x3 (by omega) (by omega) ex ez ey
        (by linear_combination hr)
    | exact not_core_of_three_odd_primes py px pz y3 (by omega) (by omega) ey ex ez
        (by linear_combination hr)
    | exact not_core_of_three_odd_primes py pz px y3 (by omega) (by omega) ey ez ex
        (by linear_combination hr)
    | exact not_core_of_three_odd_primes pz px py z3 (by omega) (by omega) ez ex ey
        (by linear_combination hr)
    | exact not_core_of_three_odd_primes pz py px z3 (by omega) (by omega) ez ey ex
        (by linear_combination hr)

end OddThreePrimes

/-! ### The 3-adic identity

Comparing 3-adic valuations of both sides of `∏ σ(p^e) = 2 ∏ (1 + p^e)`. The prime `3` itself
contributes nothing (both `σ(3^e)` and `1 + 3^e` are `1 mod 3`), so, like the 2-adic identity,
this constrains the *other* exponents. -/

section ThreeAdic

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The local 3-adic defect `v₃(σ(p^e)) - v₃(1 + p^e)` (proved below for prime `p`, `e > 0`). -/
def threeAdicDefect (p e : ℕ) : ℤ :=
  if p = 3 then 0
  else if p % 3 = 1 then (padicValNat 3 (e + 1) : ℤ)
  else if Even e then 0
  else (padicValNat 3 (e + 1) : ℤ) - padicValNat 3 e

theorem padicValNat_three_of_mod {m : ℕ} (hm : m % 3 ≠ 0) : padicValNat 3 m = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem pow_mod_three_of_mod_one {p : ℕ} (hp : p % 3 = 1) (e : ℕ) : p ^ e % 3 = 1 := by
  rw [Nat.pow_mod, hp, one_pow]; norm_num

theorem pow_mod_three_of_mod_two {p : ℕ} (hp : p % 3 = 2) (e : ℕ) :
    p ^ e % 3 = if Even e then 1 else 2 := by
  have hsq : p ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hp]
  rcases Nat.even_or_odd e with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [if_pos ⟨m, rfl⟩, ← two_mul, pow_mul, Nat.pow_mod, hsq, one_pow]; norm_num
  · rw [if_neg (by rw [Nat.not_even_iff_odd]; exact ⟨m, rfl⟩), pow_succ, pow_mul, Nat.mul_mod,
      Nat.pow_mod, hsq, one_pow, hp]; norm_num

/-- `σ(p^e) (p - 1) = p^(e+1) - 1`. -/
theorem sigma_prime_pow_mul_sub_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) * (p - 1) = p ^ (e + 1) - 1 := by
  have := sigma_prime_pow_mul_sub_one_add_one hp e
  omega

theorem sigma_prime_pow_ne_zero {p : ℕ} (hp : p.Prime) (e : ℕ) : σ 1 (p ^ e) ≠ 0 := by
  intro h0
  have hg := sigma_prime_pow_mul_sub_one_add_one hp e
  rw [h0, zero_mul, zero_add] at hg
  have := Nat.one_lt_pow (by omega : e + 1 ≠ 0) hp.one_lt
  omega

/-- The local 3-adic defect of a prime power. -/
theorem padicValNat_three_sigma_sub {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (padicValNat 3 (σ 1 (p ^ e)) : ℤ) - padicValNat 3 (1 + p ^ e) = threeAdicDefect p e := by
  have h3odd : Odd 3 := by decide
  have hσ := sigma_prime_pow_ne_zero hp e
  have hgeom := sigma_prime_pow_mul_sub_one hp e
  have hp1 : 1 < p := hp.one_lt
  unfold threeAdicDefect
  by_cases h3 : p = 3
  · subst h3
    rw [if_pos rfl]
    have hσmod : σ 1 (3 ^ e) % 3 = 1 := by
      have hg := sigma_prime_pow_mul_sub_one_add_one Nat.prime_three e
      have : 3 ^ (e + 1) % 3 = 0 := by rw [pow_succ]; simp
      omega
    have hu : (1 + 3 ^ e) % 3 = 1 := by
      obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
      rw [pow_succ]; omega
    rw [padicValNat_three_of_mod (by omega), padicValNat_three_of_mod (by omega)]
    simp
  rw [if_neg h3]
  have hp3 : ¬ 3 ∣ p := fun hd => h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 hd).symm
  have hpmod : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hpmod with h1 | h2
  · -- `p ≡ 1 (mod 3)`
    rw [if_pos h1]
    have hu : padicValNat 3 (1 + p ^ e) = 0 := by
      have := pow_mod_three_of_mod_one h1 e
      exact padicValNat_three_of_mod (by omega)
    have hlte := padicValNat.pow_sub_pow (p := 3) h3odd (x := p) (y := 1) hp1 (by omega) hp3
      (n := e + 1) (by omega)
    rw [one_pow, ← hgeom, padicValNat.mul hσ (by omega)] at hlte
    rw [hu, Nat.cast_zero, sub_zero]
    exact_mod_cast (by omega : padicValNat 3 (σ 1 (p ^ e)) = padicValNat 3 (e + 1))
  · -- `p ≡ 2 (mod 3)`
    rw [if_neg (by omega)]
    split_ifs with hev
    · have hu : padicValNat 3 (1 + p ^ e) = 0 := by
        have := pow_mod_three_of_mod_two h2 e
        rw [if_pos hev] at this
        exact padicValNat_three_of_mod (by omega)
      have hs : padicValNat 3 (σ 1 (p ^ e)) = 0 := by
        have := pow_mod_three_of_mod_two h2 (e + 1)
        rw [if_neg (by rw [Nat.not_even_iff_odd]; exact hev.add_one)] at this
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        have : 3 ∣ p ^ (e + 1) - 1 := hgeom ▸ dvd_mul_of_dvd_left hd _
        omega
      rw [hu, hs]; simp
    · have heo : Odd e := Nat.not_even_iff_odd.1 hev
      -- `v₃(1 + p^e) = v₃(p + 1) + v₃(e)`
      have hu := padicValNat.pow_add_pow (p := 3) h3odd (x := p) (y := 1) (by omega) hp3 heo
      rw [one_pow, add_comm (p ^ e)] at hu
      -- `v₃(p^(e+1) - 1) = v₃(p + 1) + v₃(e + 1)`, via `(p^2)^((e+1)/2) - 1`
      obtain ⟨m, hm⟩ := heo.add_one
      have hm' : e + 1 = 2 * m := by omega
      have hm0 : m ≠ 0 := by omega
      have hp2 : p ^ (e + 1) = (p ^ 2) ^ m := by rw [hm', pow_mul]
      have hsq : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) hp1
      have hsqmod : p ^ 2 % 3 = 1 := by
        have := pow_mod_three_of_mod_two h2 2; simpa using this
      have hlte := padicValNat.pow_sub_pow (p := 3) h3odd (x := p ^ 2) (y := 1) hsq (by omega)
        (fun hd => hp3 (Nat.prime_three.dvd_of_dvd_pow hd)) hm0
      rw [one_pow, ← hp2, ← hgeom, padicValNat.mul hσ (by omega)] at hlte
      have hpm1 : padicValNat 3 (p - 1) = 0 := padicValNat_three_of_mod (by omega)
      have hsq1 : padicValNat 3 (p ^ 2 - 1) = padicValNat 3 (p + 1) := by
        rw [show p ^ 2 - 1 = (p + 1) * (p - 1) by
          rw [sq]; obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
          simp only [Nat.add_sub_cancel]; ring_nf; omega]
        rw [padicValNat.mul (by omega) (by omega), hpm1, add_zero]
      have hm3 : padicValNat 3 (e + 1) = padicValNat 3 m := by
        rw [hm', padicValNat.mul (by norm_num) hm0, padicValNat_three_of_mod (by norm_num),
          zero_add]
      rw [hpm1, hsq1, add_zero] at hlte
      rw [hu, hm3, Nat.cast_add]
      have : padicValNat 3 (σ 1 (p ^ e)) = padicValNat 3 (p + 1) + padicValNat 3 m := by omega
      rw [this, Nat.cast_add]
      ring

/-- **The 3-adic identity.** For every member `n` of the sequence, the local 3-adic defects
sum to zero:
`∑_{p ≡ 1 (3)} v₃(e_p + 1) + ∑_{p ≡ 2 (3), e_p odd} (v₃(e_p + 1) - v₃(e_p)) = 0`,
where `p = 2` counts as `p ≡ 2 (mod 3)` and `p = 3` contributes nothing. -/
theorem three_adic_identity {n : ℕ} (h : A n) :
    ∑ p ∈ n.primeFactors, threeAdicDefect p (n.factorization p) = 0 := by
  have hn : n ≠ 0 := h.1.ne'
  have hprod := (A_iff_prod hn).1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  set S := n.primeFactors
  have hS : ∀ p ∈ S, p.Prime ∧ 0 < n.factorization p := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hp)⟩
  have hv : ∀ g : ℕ → ℕ, (∀ p ∈ S, g p ≠ 0) →
      padicValNat 3 (∏ p ∈ S, g p) = ∑ p ∈ S, padicValNat 3 (g p) := by
    intro g hg
    rw [← Nat.factorization_def _ Nat.prime_three, Nat.factorization_prod hg,
      Finset.sum_apply']
    exact Finset.sum_congr rfl fun p _ => Nat.factorization_def _ Nat.prime_three
  have hσ0 : ∀ p ∈ S, σ 1 (p ^ n.factorization p) ≠ 0 := fun p hp =>
    sigma_prime_pow_ne_zero (hS p hp).1 _
  have hu0 : ∀ p ∈ S, 1 + p ^ n.factorization p ≠ 0 := fun _ _ => by omega
  have hval := congrArg (padicValNat 3) hprod
  rw [hv _ hσ0, padicValNat.mul (by norm_num) (Finset.prod_ne_zero_iff.2 hu0),
    padicValNat_three_of_mod (by norm_num), zero_add, hv _ hu0] at hval
  have := congrArg (fun m : ℕ => (m : ℤ)) hval
  simp only [Nat.cast_sum] at this
  rw [← Finset.sum_congr rfl fun p hp =>
    padicValNat_three_sigma_sub (hS p hp).1 (hS p hp).2, Finset.sum_sub_distrib, this, sub_self]

end ThreeAdic

/-! ### Local congruences

For a member `n` and a prime power `p^e ∥ n` with `e ≥ 2`, write `m = n / p^e`. Then

  `σ(m) + 2(p-1) σ*(m) = p^e (p σ(m) - 2(p-1) σ*(m))`,

so `p^e` divides `σ(m) + 2(p-1)σ*(m)`, `p` divides `2σ*(m) - σ(m) > 0`, and
`p^(e-1) < 2σ*(m)`. For `2^a q^b` this is the step `q ∣ 3` of `two_pow_mul_prime_pow_core`. -/

section LocalCongruence

/-- The equation of a member, split at a prime power `p^e ∥ n`. -/
theorem sigma_mul_eq_of_A {n p : ℕ} (h : A n) (hp : p.Prime) (he : 0 < n.factorization p) :
    σ 1 (n / p ^ n.factorization p) * σ 1 (p ^ n.factorization p) =
      2 * (usigma (n / p ^ n.factorization p) * (1 + p ^ n.factorization p)) := by
  have hn : n ≠ 0 := h.1.ne'
  set e := n.factorization p
  set m := n / p ^ e
  have hcop : Nat.Coprime (p ^ e) m :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp hn)
  have hnm : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have h2 := h.2
  rw [← hnm, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    usigma_mul hcop] at h2
  rw [usigma_prime_pow hp he] at h2
  linarith [h2, mul_comm (σ 1 (p ^ e)) (σ 1 m), mul_comm (1 + p ^ e) (usigma m)]

/-- **Local congruence identity.** -/
theorem local_congruence_identity {n p : ℕ} (h : A n) (hp : p.Prime)
    (he : 0 < n.factorization p) :
    ((σ 1 (n / p ^ n.factorization p) : ℤ) + 2 * (p - 1) * usigma (n / p ^ n.factorization p)) =
      (p : ℤ) ^ n.factorization p *
        (p * σ 1 (n / p ^ n.factorization p) - 2 * (p - 1) * usigma (n / p ^ n.factorization p)) := by
  have heq := sigma_mul_eq_of_A h hp he
  set e := n.factorization p
  set m := n / p ^ e
  have hg := sigma_prime_pow_mul_sub_one_add_one hp e
  have hcast : (σ 1 (p ^ e) : ℤ) * ((p : ℤ) - 1) + 1 = (p : ℤ) ^ (e + 1) := by
    have := congrArg (Nat.cast : ℕ → ℤ) hg
    push_cast [Nat.cast_sub hp.one_lt.le] at this
    exact this
  have heq' : (σ 1 m : ℤ) * σ 1 (p ^ e) = 2 * ((usigma m : ℤ) * (1 + (p : ℤ) ^ e)) := by
    exact_mod_cast heq
  rw [pow_succ] at hcast
  linear_combination (-(p : ℤ) + 1) * heq' + (σ 1 m : ℤ) * hcast

/-- **Local congruences.** For `p^e ∥ n` with `e ≥ 2` and `m = n / p^e`:
`σ(m) < 2σ*(m)`, `p^e ∣ σ(m) + 2(p-1)σ*(m)`, `p ∣ 2σ*(m) - σ(m)`, and `p^(e-1) < 2σ*(m)`. -/
theorem local_congruences {n p : ℕ} (h : A n) (hp : p.Prime) (he : 2 ≤ n.factorization p) :
    σ 1 (n / p ^ n.factorization p) < 2 * usigma (n / p ^ n.factorization p) ∧
    p ^ n.factorization p ∣
      σ 1 (n / p ^ n.factorization p) + 2 * (p - 1) * usigma (n / p ^ n.factorization p) ∧
    p ∣ 2 * usigma (n / p ^ n.factorization p) - σ 1 (n / p ^ n.factorization p) ∧
    p ^ (n.factorization p - 1) < 2 * usigma (n / p ^ n.factorization p) := by
  have heq := sigma_mul_eq_of_A h hp (by omega)
  have hid := local_congruence_identity h hp (by omega)
  set e := n.factorization p
  set m := n / p ^ e
  set S := σ 1 m
  set U := usigma m
  have hp1 : 1 < p := hp.one_lt
  -- `σ(p^e) > 1 + p^e` for `e ≥ 2`
  have hbig : 1 + p ^ e < σ 1 (p ^ e) := by
    have hg := sigma_prime_pow_mul_sub_one_add_one hp e
    obtain ⟨t, rfl⟩ : ∃ t, p = t + 2 := ⟨p - 2, by omega⟩
    simp only [show t + 2 - 1 = t + 1 by omega] at hg
    have hpe : (t + 2) ^ 2 ≤ (t + 2) ^ e := Nat.pow_le_pow_right (by omega) he
    rw [pow_succ] at hg
    nlinarith
  have hS0 : 0 < S := by
    have : 0 < σ 1 (p ^ e) := by omega
    rcases Nat.eq_zero_or_pos S with h0 | h0
    · rw [h0, zero_mul] at heq
      have : 0 < U := by
        rcases Nat.eq_zero_or_pos U with hU | hU
        · exfalso
          have hm0 : m ≠ 0 := by
            have hn : n ≠ 0 := h.1.ne'
            exact (Nat.div_pos (Nat.ordProj_le p hn) (by positivity)).ne'
          have : 1 ∈ unitaryDivisors m := by
            simp [unitaryDivisors, hm0]
          have : 1 ≤ U := Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) this
          omega
        · exact hU
      have : 0 < U * (1 + p ^ e) := by positivity
      omega
    · exact h0
  have hlt : S < 2 * U := by
    by_contra hge
    push_neg at hge
    have : 2 * U * (1 + p ^ e) < S * σ 1 (p ^ e) := by
      calc 2 * U * (1 + p ^ e) ≤ S * (1 + p ^ e) := Nat.mul_le_mul_right _ hge
        _ < S * σ 1 (p ^ e) := Nat.mul_lt_mul_of_pos_left hbig hS0
    nlinarith
  -- the cofactor `K = p S - 2(p-1)U` is a positive integer
  set K : ℤ := (p : ℤ) * S - 2 * (p - 1) * U with hK
  have hpe0 : (0 : ℤ) < (p : ℤ) ^ e := by positivity
  have hKpos : 0 < K := by
    have : (0 : ℤ) < (S : ℤ) + 2 * (p - 1) * U := by
      have : (1 : ℤ) < p := by exact_mod_cast hp1
      have : (0 : ℤ) ≤ U := by positivity
      have : (0 : ℤ) < S := by exact_mod_cast hS0
      nlinarith
    rw [hid] at this
    exact pos_of_mul_pos_right this hpe0.le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, K = k := ⟨K.toNat, (Int.toNat_of_nonneg hKpos.le).symm⟩
  have hk0 : 0 < k := by omega
  have hidN : S + 2 * (p - 1) * U = p ^ e * k := by
    have : ((S + 2 * (p - 1) * U : ℕ) : ℤ) = ((p ^ e * k : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hp1.le]
      rw [← hk, hid]
    exact_mod_cast this
  refine ⟨hlt, ⟨k, hidN⟩, ?_, ?_⟩
  · -- `p ∣ 2U - S`: from `S + 2(p-1)U = p^e k`, i.e. `(2U - S) + p^e k = 2pU`
    have hpe : p ∣ p ^ e := dvd_pow_self p (by omega)
    have h1 : (2 * U - S) + p ^ e * k = p * (2 * U) := by
      have : 2 * (p - 1) * U + 2 * U = p * (2 * U) := by
        obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have : p ∣ (2 * U - S) + p ^ e * k := h1 ▸ dvd_mul_right p _
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hpe k)).1 (by rwa [add_comm] at this)
  · -- `p^e ≤ p^e k = S + 2(p-1)U < 2pU`
    have h2 : p ^ e * k < p * (2 * U) := by
      have : 2 * (p - 1) * U + 2 * U = p * (2 * U) := by
        obtain ⟨t, rfl⟩ : ∃ t, p = t + 1 := ⟨p - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; ring
      omega
    have h3 : p ^ e ≤ p ^ e * k := Nat.le_mul_of_pos_right _ hk0
    have h4 : p ^ e = p * p ^ (e - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [h4] at h3 h2
    exact Nat.lt_of_mul_lt_mul_left (h3.trans_lt h2)

end LocalCongruence

/-! ### Seed congruences for the power of 2

Write `a = v₂(n)`. The 2-part contributes `σ(2^a) = 2^(a+1) - 1` on the left and `1 + 2^a` on
the right. Their gcd divides `3`, so every other odd prime of `2^(a+1) - 1` must be absorbed by
some `1 + p^e`, and every other odd prime of `2^a + 1` by some `σ(p^e)`, with `p` an odd prime
of `n`. -/

section Seed

theorem sigma_two_pow (a : ℕ) : σ 1 (2 ^ a) + 1 = 2 ^ (a + 1) := by
  simpa using sigma_prime_pow_mul_sub_one_add_one Nat.prime_two a

/-- A prime dividing both `2^(a+1) - 1` and `2^a + 1` divides `3`. -/
theorem dvd_three_of_dvd_seed {q a : ℕ} (h1 : q ∣ σ 1 (2 ^ a)) (h2 : q ∣ 1 + 2 ^ a) : q ∣ 3 := by
  have hs := sigma_two_pow a
  have : 3 + σ 1 (2 ^ a) = 2 * (1 + 2 ^ a) := by rw [pow_succ] at hs; omega
  exact (Nat.dvd_add_right h1).1 (by rw [add_comm, this]; exact dvd_mul_of_dvd_right h2 2)

/-- The prime-power equation with the factor at `2` split off. -/
theorem seed_split {n : ℕ} (h : A n) (h2 : 2 ∈ n.primeFactors) :
    σ 1 (2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, σ 1 (p ^ n.factorization p) =
      2 * ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
  have hprod := (A_iff_prod h.1.ne').1 h
  simp only [Finsupp.prod, Nat.support_factorization] at hprod
  rw [Finset.mul_prod_erase _ (fun p => σ 1 (p ^ n.factorization p)) h2,
    Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h2]
  exact hprod

/-- **Seed congruence, left.** An odd prime `q ≠ 3` dividing `2^(a+1) - 1 = σ(2^a)`, with
`a = v₂(n)`, divides `1 + p^(v_p(n))` for some odd prime `p ∣ n`. -/
theorem seed_left {n q : ℕ} (h : A n) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hdvd : q ∣ σ 1 (2 ^ n.factorization 2)) :
    ∃ p ∈ n.primeFactors.erase 2, q ∣ 1 + p ^ n.factorization p := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit := seed_split h h2
    have : q ∣ 2 * ((1 + 2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) :=
      hsplit ▸ dvd_mul_of_dvd_left hdvd _
    rcases (Nat.Prime.dvd_mul hq).1 this with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 h') hq2
    rcases (Nat.Prime.dvd_mul hq).1 h' with h'' | h''
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1
        (dvd_three_of_dvd_seed hdvd h'')) hq3
    · exact (Prime.dvd_finset_prod_iff hq.prime _).1 h''
  · have h0 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    rw [h0, pow_zero, ArithmeticFunction.sigma_one_apply] at hdvd
    simp at hdvd
    exact absurd hdvd hq.one_lt.ne'

/-- **Seed congruence, right.** An odd prime `q ≠ 3` dividing `2^a + 1`, with `a = v₂(n)`,
divides `σ(p^(v_p(n)))` for some odd prime `p ∣ n`. -/
theorem seed_right {n q : ℕ} (h : A n) (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3)
    (hdvd : q ∣ 1 + 2 ^ n.factorization 2) :
    ∃ p ∈ n.primeFactors.erase 2, q ∣ σ 1 (p ^ n.factorization p) := by
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit := seed_split h h2
    have : q ∣ σ 1 (2 ^ n.factorization 2) *
        ∏ p ∈ n.primeFactors.erase 2, σ 1 (p ^ n.factorization p) :=
      hsplit ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdvd _) 2
    rcases (Nat.Prime.dvd_mul hq).1 this with h' | h'
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1
        (dvd_three_of_dvd_seed h' hdvd)) hq3
    · exact (Prime.dvd_finset_prod_iff hq.prime _).1 h'
  · have h0 : n.factorization 2 = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    rw [h0, pow_zero] at hdvd
    have : q ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have := hq.two_le
    omega

end Seed

/-! ### Upper bounds for free: the conjecture only needs lower bounds

With `a = v₂(n) ≥ 2` and `b = v₃(n) ≥ 2`, all remaining factors `σ(p^e)/(1+p^e)` are `≥ 1`, so
`σ(2^a) σ(3^b) ≤ 2 (1 + 2^a)(1 + 3^b)`. Writing `X = 2^a`, `Y = 3^b`, this gives
`2XY ≤ 6X + 7Y + 3`, which forces `X = 4` and `Y ≤ 27`. If `Y = 27` the inequality is an
equality, so every other prime occurs exactly once. -/

section UpperBounds

theorem one_add_pow_le_sigma {p e : ℕ} (hp : p.Prime) (he : 0 < e) : 1 + p ^ e ≤ σ 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [pow_zero]
  omega

theorem one_add_pow_lt_sigma {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) : 1 + p ^ e < σ 1 (p ^ e) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 2 := ⟨e - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [pow_zero, zero_add, pow_one]
  have := hp.pos
  omega

/-- The prime-power equation with the factors at `2` and `3` split off. -/
theorem split_two_three {n : ℕ} (h : A n) (h2 : 2 ∈ n.primeFactors) (h3 : 3 ∈ n.primeFactors) :
    σ 1 (2 ^ n.factorization 2) * σ 1 (3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3, σ 1 (p ^ n.factorization p) =
      2 * ((1 + 2 ^ n.factorization 2) * (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) := by
  have hs := seed_split h h2
  have h3' : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.2 ⟨by norm_num, h3⟩
  rw [← Finset.mul_prod_erase _ (fun p => σ 1 (p ^ n.factorization p)) h3',
    ← Finset.mul_prod_erase _ (fun p => 1 + p ^ n.factorization p) h3'] at hs
  simp only [mul_assoc] at hs ⊢
  exact hs

theorem prod_one_add_le_prod_sigma {n : ℕ} (hn : n ≠ 0) (S : Finset ℕ) (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, (1 + p ^ n.factorization p) ≤ ∏ p ∈ S, σ 1 (p ^ n.factorization p) := by
  apply Finset.prod_le_prod'
  intro p hp
  have hp' := hS hp
  exact one_add_pow_le_sigma (Nat.prime_of_mem_primeFactors hp')
    ((Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn
      (Nat.dvd_of_mem_primeFactors hp'))

/-- **Upper bounds are automatic.** If `4 ∣ n` and `9 ∣ n` for a member `n`, then `v₂(n) = 2`
and `v₃(n) ≤ 3`. -/
theorem factorization_two_eq_and_three_le {n : ℕ} (h : A n)
    (h2 : 2 ≤ n.factorization 2) (h3 : 2 ≤ n.factorization 3) :
    n.factorization 2 = 2 ∧ n.factorization 3 ≤ 3 := by
  have hn : n ≠ 0 := h.1.ne'
  have m2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have m3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have hsplit := split_two_three h m2 m3
  have hle := prod_one_add_le_prod_sigma hn ((n.primeFactors.erase 2).erase 3)
    (fun p hp => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp))
  have hPu : 0 < ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) :=
    Finset.prod_pos fun _ _ => by omega
  generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p) = Pu
    at hsplit hle hPu
  generalize ∏ p ∈ (n.primeFactors.erase 2).erase 3, σ 1 (p ^ n.factorization p) = Ps
    at hsplit hle
  set a := n.factorization 2
  set b := n.factorization 3
  have e2 := sigma_two_pow a
  have e3 := sigma_prime_pow_mul_sub_one_add_one Nat.prime_three b
  simp only [show (3 : ℕ) - 1 = 2 from rfl] at e3
  rw [pow_succ] at e2 e3
  generalize σ 1 (2 ^ a) = S2 at e2 hsplit
  generalize σ 1 (3 ^ b) = S3 at e3 hsplit
  have hX4 : 4 ≤ 2 ^ a := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h2
  have hY9 : 9 ≤ 3 ^ b := calc 9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) h3
  generalize hX : 2 ^ a = X at e2 hsplit hX4
  generalize hY : 3 ^ b = Y at e3 hsplit hY9
  -- `S2 S3 ≤ 2 (1+X)(1+Y)` because `Ps ≥ Pu > 0`
  have hineq : S2 * S3 ≤ 2 * ((1 + X) * (1 + Y)) := by
    by_contra hc
    replace hc := not_le.1 hc
    have : 2 * ((1 + X) * (1 + Y)) * Pu < S2 * S3 * Ps :=
      Nat.mul_lt_mul_of_lt_of_le hc hle (hPu.trans_le hle)
    nlinarith
  have key : 2 * X * Y ≤ 6 * X + 7 * Y + 3 := by
    obtain ⟨x, rfl⟩ : ∃ x, X = x + 1 := ⟨X - 1, by omega⟩
    obtain ⟨y, rfl⟩ : ∃ y, Y = y + 1 := ⟨Y - 1, by omega⟩
    have hs2 : S2 = 2 * x + 1 := by omega
    have hs3 : 2 * S3 = 3 * y + 2 := by omega
    subst hs2
    nlinarith
  have hX8 : X < 8 := by
    by_contra hc
    replace hc := not_lt.1 hc
    nlinarith
  have ha : a = 2 := by
    have : 2 ^ a < 2 ^ 3 := by rw [hX]; omega
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    omega
  refine ⟨ha, ?_⟩
  have hXv : X = 4 := by rw [← hX, ha]; norm_num
  rw [hXv] at key
  have hY27 : 3 ^ b ≤ 3 ^ 3 := by rw [hY]; omega
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hY27

/-- **Classification in the branch `27 ∣ n`.** If `4 ∣ n` and `27 ∣ n` for a member `n`, then
`v₂(n) = 2`, `v₃(n) = 3`, and every prime `p ≥ 5` of `n` occurs exactly once; that is,
`n = 108 s` with `s` squarefree and coprime to `6`. -/
theorem eq_108_mul_squarefree {n : ℕ} (h : A n) (h2 : 2 ≤ n.factorization 2)
    (h3 : 3 ≤ n.factorization 3) :
    n.factorization 2 = 2 ∧ n.factorization 3 = 3 ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
  obtain ⟨ha, hb⟩ := factorization_two_eq_and_three_le h h2 (by omega)
  have hb3 : n.factorization 3 = 3 := by omega
  refine ⟨ha, hb3, ?_⟩
  intro p hp hp2 hp3
  have hn : n ≠ 0 := h.1.ne'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  have he2 : 2 ≤ n.factorization p := by omega
  have m2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have m3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have hsplit := split_two_three h m2 m3
  rw [ha, hb3, show σ 1 (2 ^ 2) = 7 by decide, show σ 1 (3 ^ 3) = 40 by decide] at hsplit
  have hpS : p ∈ (n.primeFactors.erase 2).erase 3 :=
    Finset.mem_erase.2 ⟨hp3, Finset.mem_erase.2 ⟨hp2, hp⟩⟩
  have hlt : ∏ q ∈ (n.primeFactors.erase 2).erase 3, (1 + q ^ n.factorization q) <
      ∏ q ∈ (n.primeFactors.erase 2).erase 3, σ 1 (q ^ n.factorization q) := by
    refine Finset.prod_lt_prod (fun q _ => by omega) (fun q hq => ?_)
      ⟨p, hpS, one_add_pow_lt_sigma hpp he2⟩
    have hq' : q ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hq)
    exact one_add_pow_le_sigma (Nat.prime_of_mem_primeFactors hq')
      ((Nat.prime_of_mem_primeFactors hq').factorization_pos_of_dvd hn
        (Nat.dvd_of_mem_primeFactors hq'))
  norm_num at hsplit
  omega

/-- **The conjecture reduces to lower bounds.** If every member satisfies `4 ∣ n` and `27 ∣ n`,
then `ExponentPinning` holds, hence `mod_216_of_a`. The upper bounds `v₂ ≤ 2`, `v₃ ≤ 3` come
for free (`eq_108_mul_squarefree`). -/
theorem exponentPinning_of_lower_bounds
    (hlow : ∀ n, A n → 2 ≤ n.factorization 2 ∧ 3 ≤ n.factorization 3) : ExponentPinning := by
  intro n hn
  obtain ⟨h2, h3⟩ := hlow n hn
  obtain ⟨ha, hb, -⟩ := eq_108_mul_squarefree hn h2 h3
  refine ⟨ha, ?_⟩
  rw [show (27 : ℕ) = 3 ^ 3 by norm_num]
  exact (Nat.prime_three.pow_dvd_iff_le_factorization hn.1.ne').2 hb.ge

end UpperBounds

/-! ### The branch `v₂ = v₃ = 2`

If `v₂(n) = v₃(n) = 2`, the remaining squared primes must have ratio product `100/91`. No single
prime power has ratio `100/91`, so at least two further primes occur squared. As a corollary, no
even core with three primes contains `3`. -/

section BranchThreeSquared

/-- No prime power `s^c` with `s ≥ 5`, `c ≥ 2` has ratio `σ(s^c)/(1 + s^c) = 100/91`. -/
theorem ratio_ne_100_91 {s c : ℕ} (hs : s.Prime) (h5 : 5 ≤ s) (hc : 2 ≤ c) :
    ratio s c ≠ 100 / 91 := by
  intro h
  by_cases h13 : 13 ≤ s
  · have := (ratio_lt hs (e := c)).trans_le (div_sub_one_le (by norm_num) h13)
    rw [h] at this
    norm_num at this
  · have hm := ratio_mono hs hc
    interval_cases s <;> norm_num at hs
    · rw [h, ratio_val (by norm_num)] at hm; norm_num at hm
    · rw [h, ratio_val (by norm_num)] at hm; norm_num at hm
    · rcases (by omega : c = 2 ∨ 3 ≤ c) with rfl | hc3
      · rw [ratio_val (by norm_num)] at h; norm_num at h
      · have := ratio_mono (p := 11) (by norm_num) hc3
        rw [h, ratio_val (by norm_num)] at this; norm_num at this

theorem sigma_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 1) = 1 + p ^ 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp [Finset.sum_range_succ, add_comm]

/-- **Branch `v₂ = v₃ = 2`.** If `4 ∣ n`, `v₃(n) = 2` for a member `n`, then at least two primes
`p ≥ 5` occur in `n` with exponent `≥ 2`. -/
theorem two_le_card_squared_of_three_sq {n : ℕ} (h : A n) (h2 : 2 ≤ n.factorization 2)
    (h3 : n.factorization 3 = 2) :
    2 ≤ (((n.primeFactors.erase 2).erase 3).filter (fun p => 2 ≤ n.factorization p)).card := by
  have hn : n ≠ 0 := h.1.ne'
  obtain ⟨ha, -⟩ := factorization_two_eq_and_three_le h h2 (by omega)
  have m2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have m3 : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.2 (by omega)
  have hsplit := split_two_three h m2 m3
  rw [ha, h3, show σ 1 (2 ^ 2) = 7 by decide, show σ 1 (3 ^ 2) = 13 by decide] at hsplit
  set S := (n.primeFactors.erase 2).erase 3
  set T := S.filter (fun p => 2 ≤ n.factorization p)
  have hSsub : ∀ p ∈ S, p ∈ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
  -- primes of `S` outside `T` occur exactly once, so their factors cancel
  have hrest : ∏ p ∈ S.filter (fun p => ¬ 2 ≤ n.factorization p), σ 1 (p ^ n.factorization p) =
      ∏ p ∈ S.filter (fun p => ¬ 2 ≤ n.factorization p), (1 + p ^ n.factorization p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨hpS, hlt⟩ := Finset.mem_filter.1 hp
    have hpp := Nat.prime_of_mem_primeFactors (hSsub p hpS)
    have hpos := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (hSsub p hpS))
    rw [show n.factorization p = 1 by omega]
    exact sigma_prime_eq hpp
  rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => 2 ≤ n.factorization p),
    ← Finset.prod_filter_mul_prod_filter_not S (fun p => 2 ≤ n.factorization p), hrest] at hsplit
  set PT := ∏ p ∈ T, σ 1 (p ^ n.factorization p)
  set UT := ∏ p ∈ T, (1 + p ^ n.factorization p)
  set Q := ∏ p ∈ S.filter (fun p => ¬ 2 ≤ n.factorization p), (1 + p ^ n.factorization p)
  have hQ : 0 < Q := Finset.prod_pos fun _ _ => by omega
  have hT : 91 * PT = 100 * UT := by
    have h' : (91 * PT) * Q = (100 * UT) * Q := by
      have := hsplit
      norm_num at this
      ring_nf at this ⊢
      linarith
    exact Nat.eq_of_mul_eq_mul_right hQ h'
  by_contra hlt
  rcases (by omega : T.card = 0 ∨ T.card = 1) with h0 | h1
  · have : T = ∅ := Finset.card_eq_zero.1 h0
    simp only [PT, UT, this, Finset.prod_empty] at hT
    omega
  · obtain ⟨s, hTs⟩ := Finset.card_eq_one.1 h1
    have hsT : s ∈ T := by rw [hTs]; exact Finset.mem_singleton_self s
    obtain ⟨hsS, hs2⟩ := Finset.mem_filter.1 hsT
    have hs := Nat.prime_of_mem_primeFactors (hSsub s hsS)
    have hs23 : s ≠ 2 ∧ s ≠ 3 := by
      simp only [S, Finset.mem_erase] at hsS; exact ⟨hsS.2.1, hsS.1⟩
    have hs5 : 5 ≤ s := by
      have := hs.two_le
      rcases (by omega : s = 4 ∨ 5 ≤ s ∨ s = 2 ∨ s = 3) with h4 | h5 | h | h
      · subst h4; norm_num at hs
      · exact h5
      · exact absurd h hs23.1
      · exact absurd h hs23.2
    simp only [PT, UT, hTs, Finset.prod_singleton] at hT
    apply ratio_ne_100_91 hs hs5 hs2
    unfold ratio
    have hpos : (0 : ℚ) < 1 + (s : ℚ) ^ n.factorization s := by positivity
    rw [div_eq_div_iff hpos.ne' (by norm_num)]
    exact_mod_cast (by linarith : σ 1 (s ^ n.factorization s) * 91 =
      100 * (1 + s ^ n.factorization s))

/-- **No even three-prime core contains `3`.** If `n` is a member whose prime factors are exactly
`2, 3, s`, then some exponent is `1`. -/
theorem not_core_two_three_prime {n s : ℕ} (h : A n) (hS : n.primeFactors = {2, 3, s})
    (hs : s ≠ 2 ∧ s ≠ 3) (hpow : ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p) : False := by
  have mem : ∀ p ∈ ({2, 3, s} : Finset ℕ), p ∈ n.primeFactors := fun p hp => hS ▸ hp
  have h2 := hpow 2 (mem 2 (by simp))
  have h3 := hpow 3 (mem 3 (by simp))
  have hsp := hpow s (mem s (by simp))
  obtain ⟨-, hb⟩ := factorization_two_eq_and_three_le h h2 h3
  rcases (by omega : n.factorization 3 = 2 ∨ 3 ≤ n.factorization 3) with hb2 | hb3
  · have hc := two_le_card_squared_of_three_sq h h2 hb2
    have hsub : ((n.primeFactors.erase 2).erase 3).filter (fun p => 2 ≤ n.factorization p) ⊆
        {s} := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_erase, hS, Finset.mem_insert,
        Finset.mem_singleton] at hp
      simp only [Finset.mem_singleton]
      omega
    have := Finset.card_le_card hsub
    simp at this
    omega
  · obtain ⟨-, -, hone⟩ := eq_108_mul_squarefree h h2 hb3
    have := hone s (mem s (by simp)) hs.1 hs.2
    omega

end BranchThreeSquared

/-! ### Even three-prime cores: the key identity and the sandwich inequality

For a core `2^a P^e R^f` put `N = 2^(a+1) - 1`, `x = P^e`, `y = R^f`, `sP = σ(P^e)`, `sR = σ(R^f)`,
`δ = 3(P-1) - N`, `D = (N+3)(1+x) - N sP`, `T = δR - (N+3)(P-1)`. The equation
`N sP sR = (N+3)(1+x)(1+y)` forces `-T · D · (y - R) = (N+3)(P+1)N(y-R) + δD(R²-1)`, so `-T` is a
positive integer and `D(y-R) ≤ (N+3)(P+1)N(y-R) + δD(R²-1)`. Every case of the paper proof
(docs/A063880.md, "no even three-prime core") is a contradiction with this inequality. -/

section EvenThreeSandwich

/-- **Key identity** (pure algebra over `ℤ`). -/
theorem even3_key_identity {P R x y N sP sR : ℤ}
    (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y)) :
    -((3 * (P - 1) - N) * R - (N + 3) * (P - 1)) * ((N + 3) * (1 + x) - N * sP) * (y - R) =
      (N + 3) * (P + 1) * N * (y - R) +
        (3 * (P - 1) - N) * ((N + 3) * (1 + x) - N * sP) * (R ^ 2 - 1) := by
  linear_combination (R - 1) * (3 * (P - 1) - N) * hE - (3 * (P - 1) - N) * N * sP * hR
    - N * (N + 3) * (y - R) * hP

/-- **Sandwich inequality.** Under the positivity conditions of the proof, `-T ≥ 1`. -/
theorem even3_sandwich {P R x y N sP sR : ℤ}
    (hP : (P - 1) * sP = P * x - 1) (hR : (R - 1) * sR = R * y - 1)
    (hE : N * sP * sR = (N + 3) * (1 + x) * (1 + y))
    (hN : 1 ≤ N) (hδ : 0 ≤ 3 * (P - 1) - N) (hR1 : 1 ≤ R)
    (hD : 0 < (N + 3) * (1 + x) - N * sP) (hy : R < y) :
    1 ≤ -((3 * (P - 1) - N) * R - (N + 3) * (P - 1)) ∧
    ((N + 3) * (1 + x) - N * sP) * (y - R) ≤
      (N + 3) * (P + 1) * N * (y - R) +
        (3 * (P - 1) - N) * ((N + 3) * (1 + x) - N * sP) * (R ^ 2 - 1) := by
  have key := even3_key_identity hP hR hE
  generalize hT : -((3 * (P - 1) - N) * R - (N + 3) * (P - 1)) = T at key ⊢
  generalize hDdef : (N + 3) * (1 + x) - N * sP = D at key hD ⊢
  generalize hδdef : 3 * (P - 1) - N = δ at key hδ ⊢
  have hyR : 0 < y - R := by linarith
  have h1 : 0 < (N + 3) * (P + 1) * N * (y - R) := by
    apply mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) hyR
  have h2 : 0 ≤ δ * D * (R ^ 2 - 1) :=
    mul_nonneg (mul_nonneg hδ hD.le) (by nlinarith)
  have hTD : 0 < T * (D * (y - R)) := by rw [← mul_assoc]; linarith
  have hT1 : 1 ≤ T := by
    by_contra hc
    have : T ≤ 0 := by omega
    nlinarith [mul_pos hD hyR]
  refine ⟨hT1, ?_⟩
  nlinarith [mul_pos hD hyR]

/-- Bridge from `σ` on prime powers to the hypotheses `hP`, `hR` above. -/
theorem sigma_prime_pow_int {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ((p : ℤ) - 1) * (σ 1 (p ^ k) : ℤ) = (p : ℤ) * ((p : ℤ) ^ k) - 1 := by
  have h := sigma_prime_pow_mul_sub_one_add_one hp k
  have h1 : 1 ≤ p := hp.one_lt.le
  have : ((σ 1 (p ^ k) * (p - 1) + 1 : ℕ) : ℤ) = ((p ^ (k + 1) : ℕ) : ℤ) := by rw [h]
  push_cast [Nat.cast_sub h1] at this
  linear_combination this

end EvenThreeSandwich

end OeisA63880
