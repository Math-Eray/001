/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Difference between $n \tau(n)$ and $\sum_{d \mid n, d < n} d \tau(d)$

The sequence $a(n) = n \tau(n) - \sum_{d \mid n, d < n} d \tau(d)$, where $\tau(n)$ is the number
of divisors of $n$.

*References:*
- [A245212](https://oeis.org/A245212)
-/

@[expose] public section

namespace OeisA245212

open Nat Finset
open scoped ArithmeticFunction.sigma

/-- $a(n) = n \tau(n) - \sum_{d \mid n, d < n} d \tau(d)$, where $\tau(n)$
is the number of divisors of $n$. -/
def a (n : ℕ) : ℤ :=
  (n : ℤ) * (n.divisors.card : ℤ) - ∑ d ∈ n.properDivisors, (d : ℤ) * (d.divisors.card : ℤ)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 9 := by rfl

/-- The sequence is not multiplicative: $a(6) = 13$ but $a(2) a(3) = 15$. -/
@[category test, AMS 11]
theorem a_six_ne_mul : a 6 ≠ a 2 * a 3 := by decide

/-- For $n \ne 0$, $a(n) = 2 n \tau(n) - \sum_{d \mid n} d \tau(d)$. -/
@[category API, AMS 11]
theorem a_eq (n : ℕ) (hn : n ≠ 0) :
    a n = 2 * (n * n.divisors.card) - ∑ d ∈ n.divisors, (d : ℤ) * d.divisors.card := by
  have h := sum_cons (f := fun d : ℕ => (d : ℤ) * d.divisors.card)
    (self_notMem_properDivisors (n := n))
  rw [cons_self_properDivisors hn] at h
  rw [a, h]
  ring

/-- $a(2^k) = \sigma(2^k)$. -/
@[category API, AMS 11]
theorem a_two_pow (k : ℕ) : a (2 ^ k) = σ 1 (2 ^ k) := by
  have hτ : ∀ i : ℕ, (((2 : ℕ) ^ i).divisors.card : ℤ) = i + 1 := by
    intro i
    rw [divisors_prime_pow prime_two, card_map, card_range]
    push_cast
    ring
  rw [a, properDivisors_prime_pow prime_two, ArithmeticFunction.sigma_one_apply_prime_pow prime_two]
  simp only [sum_map, Function.Embedding.coeFn_mk, hτ]
  push_cast
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, sum_range_succ (n := k + 1)]
    push_cast at ih ⊢
    linear_combination ih

/-- Every power of $2$ satisfies $a(n) = \sigma(n)$. -/
@[category API, AMS 11]
theorem a_eq_sigma_of_eq_two_pow (n : ℕ) (h : ∃ k : ℕ, n = 2 ^ k) : a n = (σ 1 n : ℤ) := by
  obtain ⟨k, rfl⟩ := h
  exact a_two_pow k

/-- $\sum_{d \mid n} (n/d) \sigma(d) = \sum_{d \mid n} d \tau(d)$, since both sides are
$(\mathrm{id} * \mathrm{id} * 1)(n)$. -/
@[category API, AMS 11]
theorem sum_div_mul_sigma_one (n : ℕ) :
    ∑ d ∈ n.divisors, (n / d) * σ 1 d = ∑ d ∈ n.divisors, d * d.divisors.card := by
  open ArithmeticFunction in
  have hpow : (pow 1 : ArithmeticFunction ℕ) = ArithmeticFunction.id := by
    ext m
    simp [pow_apply]
  have hσ : σ 1 = zeta * ArithmeticFunction.id := by
    rw [← hpow, zeta_mul_pow_eq_sigma]
  have hid : ArithmeticFunction.id * ArithmeticFunction.id =
      pmul ArithmeticFunction.id (σ 0) := by
    ext m
    rw [mul_apply, sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.id x *
      ArithmeticFunction.id y), pmul_apply, sigma_zero_apply]
    simp only [id_apply]
    rw [sum_congr rfl fun i hi => Nat.div_mul_cancel (dvd_of_mem_divisors hi), sum_const,
      smul_eq_mul, mul_comm]
  have key : ArithmeticFunction.id * σ 1 = pmul ArithmeticFunction.id (σ 0) * zeta := by
    rw [hσ, ← hid]
    ring
  have := congrArg (· n) key
  rw [mul_apply, sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.id x * (σ 1) y),
    ← natCoe_nat zeta, coe_mul_zeta_apply] at this
  simpa [id_apply, pmul_apply, sigma_zero_apply] using this

/-- For $n > 0$, $a(n) - \sigma(n) = \sum_{d \mid n} (n/d)(2d - 1 - \sigma(d))$. -/
@[category API, AMS 11]
theorem a_sub_sigma_eq_sum (n : ℕ) (hn : 0 < n) :
    a n - (σ 1 n : ℤ) =
      ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (2 * (d : ℤ) - 1 - (σ 1 d : ℤ)) := by
  have h1 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (d : ℤ) = n * n.divisors.card := by
    rw [sum_congr rfl fun d hd => by
      rw [← Nat.cast_mul, Nat.div_mul_cancel (dvd_of_mem_divisors hd)], sum_const,
      nsmul_eq_mul, mul_comm]
  have h2 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) = σ 1 n := by
    rw [sum_div_divisors n (fun d => (d : ℤ)), ArithmeticFunction.sigma_one_apply]
    push_cast
    rfl
  have h3 : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (σ 1 d : ℤ) =
      ∑ d ∈ n.divisors, (d : ℤ) * d.divisors.card := by
    exact_mod_cast sum_div_mul_sigma_one n
  have hs : ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (2 * (d : ℤ) - 1 - (σ 1 d : ℤ)) =
      2 * ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (d : ℤ) -
        ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) -
        ∑ d ∈ n.divisors, ((n / d : ℕ) : ℤ) * (σ 1 d : ℤ) := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  rw [hs, h1, h2, h3, a_eq n hn.ne']
  ring

/-- For a prime $p$, $a(p^e) - \sigma(p^e) = (p - 2) \sum_{k < e} (k + 1) p^k$. -/
@[category API, AMS 11]
theorem a_sub_sigma_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    a (p ^ e) - (σ 1 (p ^ e) : ℤ) =
      ((p : ℤ) - 2) * ∑ k ∈ range e, ((k : ℤ) + 1) * (p : ℤ) ^ k := by
  have hτ : ∀ i : ℕ, ((p ^ i).divisors.card : ℤ) = i + 1 := by
    intro i
    rw [divisors_prime_pow hp, card_map, card_range]
    push_cast
    ring
  rw [a, properDivisors_prime_pow hp, ArithmeticFunction.sigma_one_apply_prime_pow hp]
  simp only [sum_map, Function.Embedding.coeFn_mk, hτ]
  push_cast
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [sum_range_succ] at ih ⊢
    push_cast at ih ⊢
    linear_combination ih

/-- The prime-power case of the conjecture: if $a(p^e) = \sigma(p^e)$, then $e = 0$ or
$p = 2$. -/
@[category API, AMS 11]
theorem eq_of_a_prime_pow_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ)
    (h : a (p ^ e) = (σ 1 (p ^ e) : ℤ)) : e = 0 ∨ p = 2 := by
  by_contra! hne
  have hp3 : (0 : ℤ) < p - 2 := by
    have := lt_of_le_of_ne hp.two_le (Ne.symm hne.2)
    omega
  have hsum : 0 < ∑ k ∈ range e, ((k : ℤ) + 1) * (p : ℤ) ^ k :=
    sum_pos (fun k _ => mul_pos (by positivity) (pow_pos (by exact_mod_cast hp.pos) k))
      (nonempty_range_iff.mpr hne.1)
  have := a_sub_sigma_prime_pow hp e
  rw [h, sub_self] at this
  nlinarith [mul_pos hp3 hsum]

/-- Conjecture: $a(n) = \sigma(n)$ iff $n$ is a power of $2$ (A000079). -/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (h : 0 < n) :
    a n = (σ 1 n : ℤ) ↔ ∃ k : ℕ, n = 2 ^ k := by
  refine ⟨fun _ => ?_, a_eq_sigma_of_eq_two_pow n⟩
  sorry

end OeisA245212
