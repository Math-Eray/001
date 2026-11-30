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
* `mod_216_iff_exponentPinning` : the open theorem is *equivalent* to `ExponentPinning`
  (step 2), which is the genuinely open part and is NOT proved here.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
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

end OeisA63880
