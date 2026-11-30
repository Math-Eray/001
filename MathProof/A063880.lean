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
* `mod_216_iff_exponentPinning` : the open theorem is *equivalent* to `ExponentPinning`
  (step 2), which is the genuinely open part and is NOT proved here.
-/
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Squarefree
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

end OeisA63880
