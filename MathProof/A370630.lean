/-
OEIS A370630: complete machine-checked proof of Rémy Sigrist's permutation conjecture,
its abstract bounded-run generalization, and an explicit effective appearance bound.

Sequence A370630: lexicographically earliest sequence of distinct positive integers
such that the Zeckendorf expansions of two consecutive terms have exactly one common term.
  1, 4, 3, 11, 8, 9, 6, 5, 7, 2, 10, 12, ...

Zero `sorry`; depends only on standard axioms `[propext, Classical.choice, Quot.sound]`.
-/
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic

/-!
# OEIS A370630: Permutation Conjecture (Proved)

We formalize:
1. Zeckendorf representation `zeck : ℕ → Finset ℕ` via `Nat.fib`, including existence,
   uniqueness, max-bit characterization (`Nat.fib (H + 2) ≤ m ∧ m < Nat.fib (H + 3)`),
   and strict order-preservation of the Fibbinary encoding `fibbin`.
2. Infinite extendability and greedy definition `seqFrom x₀ hx₀` (with `a370630 n`
   as the 1-indexed OEIS sequence starting at `1`), plus initial values `1, 4, 3`.
3. **Theorem 1** (`seqFrom_surjective`, `a370630_bijective`): A370630 (and its greedy
   continuation from any positive integer `x₀`) is a permutation of the positive integers.
4. **Theorem 2** (`BoundedRunFamily.greedy_surjective`): abstract generalization to any
   subset family satisfying max-dominance (O1), `g`-sparse pairs (W1), and bounded top
   `1`-runs of length `< d` (W2).
5. **Theorem 3** (`a370630_effective_bound`): explicit effective bound
   `∃ n < Nat.fib (maxBit M + 2 * M + 3 + 3 * M * 2 ^ M), seqFrom 1 one_pos n = M`.
-/

namespace OeisA370630

open Nat Finset

/-! ## Section 1: Zeckendorf Representation and Fibbinary Order-Preservation -/

/-- A finite set of natural numbers is a valid Zeckendorf support iff it contains no
two consecutive indices. -/
def IsZeck (S : Finset ℕ) : Prop :=
  ∀ j ∈ S, j + 1 ∉ S

instance : DecidablePred IsZeck :=
  fun S => inferInstanceAs (Decidable (∀ j ∈ S, j + 1 ∉ S))

/-- Value of a Zeckendorf support `S` as `∑ j ∈ S, F_{j+2}`. -/
def zeckVal (S : Finset ℕ) : ℕ :=
  S.sum (fun j => Nat.fib (j + 2))

/-- Fibbinary encoding (OEIS A003714) of a support `S`: `∑ j ∈ S, 2^j`. -/
def binVal (S : Finset ℕ) : ℕ :=
  S.sum (fun j => 2 ^ j)

lemma fib_add_two_pos (j : ℕ) : 0 < Nat.fib (j + 2) :=
  Nat.fib_pos.mpr (by omega)

lemma fib_add_two_lt_succ (j : ℕ) : Nat.fib (j + 2) < Nat.fib (j + 3) := by
  have h1 : Nat.fib (j + 3) = Nat.fib (j + 1) + Nat.fib (j + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := j + 1)
  have hpos : 0 < Nat.fib (j + 1) := Nat.fib_pos.mpr (by omega)
  omega

lemma fib_add_two_strictMono : StrictMono (fun j => Nat.fib (j + 2)) :=
  strictMono_nat_of_lt_succ fib_add_two_lt_succ

lemma lt_fib_add_two (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt := fib_add_two_lt_succ k
    have heq : k + 1 + 2 = k + 3 := by omega
    rw [heq]
    omega

lemma isZeck_subset {S T : Finset ℕ} (hT : IsZeck T) (hST : S ⊆ T) : IsZeck S :=
  fun j hj h1 => hT j (hST hj) (hST h1)

lemma fib_le_zeckVal {S : Finset ℕ} {j : ℕ} (hj : j ∈ S) :
    Nat.fib (j + 2) ≤ zeckVal S :=
  Finset.single_le_sum (f := fun i => Nat.fib (i + 2)) (fun _ _ => Nat.zero_le _) hj

lemma zeckVal_lt_fib_of_le :
    ∀ H : ℕ, ∀ S : Finset ℕ, IsZeck S → (∀ j ∈ S, j ≤ H) → zeckVal S < Nat.fib (H + 3) := by
  intro H
  induction H using Nat.strongRecOn with
  | ind H ih =>
    intro S hS hle
    by_cases hH : H ∈ S
    · have hsum : zeckVal S = Nat.fib (H + 2) + zeckVal (S.erase H) := by
        unfold zeckVal
        rw [Finset.add_sum_erase S (fun j => Nat.fib (j + 2)) hH]
      rcases H with _ | H'
      · have hemp : S.erase 0 = ∅ := by
          ext j
          simp only [mem_erase, notMem_empty, iff_false, not_and]
          intro hne hj
          exact hne (Nat.eq_zero_of_le_zero (hle j hj))
        rw [hsum, hemp]
        simp only [zeckVal, sum_empty, add_zero]
        decide
      · rcases H' with _ | H''
        · have hemp : S.erase 1 = ∅ := by
            ext j
            simp only [mem_erase, notMem_empty, iff_false, not_and]
            intro hne hj
            have hjle := hle j hj
            have hj0 : j = 0 := by omega
            subst hj0
            exact hS 0 hj hH
          rw [hsum, hemp]
          simp only [zeckVal, sum_empty, add_zero]
          decide
        · have hsub : ∀ j ∈ S.erase (H'' + 2), j ≤ H'' := by
            intro j hj
            rw [mem_erase] at hj
            have hjle := hle j hj.2
            by_contra hgt
            have hj1 : j = H'' + 1 := by omega
            subst hj1
            exact hS (H'' + 1) hj.2 hH
          have hlt := ih H'' (by omega) (S.erase (H'' + 2))
            (isZeck_subset hS (erase_subset _ _)) hsub
          have hfib : Nat.fib (H'' + 5) = Nat.fib (H'' + 3) + Nat.fib (H'' + 4) := by
            simpa [Nat.add_assoc] using Nat.fib_add_two (n := H'' + 3)
          change zeckVal S < Nat.fib (H'' + 5)
          change zeckVal S = Nat.fib (H'' + 4) + zeckVal (S.erase (H'' + 2)) at hsum
          omega
    · rcases H with _ | H'
      · have hemp : S = ∅ := by
          ext j
          simp only [notMem_empty, iff_false]
          intro hj
          have := hle j hj
          have hj0 : j = 0 := by omega
          subst hj0
          exact hH hj
        rw [hemp]
        simp only [zeckVal, sum_empty]
        decide
      · have hsub : ∀ j ∈ S, j ≤ H' := by
          intro j hj
          have := hle j hj
          have hne : j ≠ H' + 1 := fun h => hH (h ▸ hj)
          omega
        have hlt := ih H' (by omega) S hS hsub
        have hstep : Nat.fib (H' + 3) < Nat.fib (H' + 4) := fib_add_two_lt_succ (H' + 1)
        have heq : H' + 1 + 3 = H' + 4 := by omega
        rw [heq]
        omega

lemma zeckVal_lt_fib_of_lt {S : Finset ℕ} (hS : IsZeck S) {k : ℕ} (hlt : ∀ j ∈ S, j < k) :
    zeckVal S < Nat.fib (k + 2) := by
  rcases k with _ | H
  · have hemp : S = ∅ := by
      ext j
      simp only [notMem_empty, iff_false]
      intro hj
      exact Nat.not_lt_zero j (hlt j hj)
    rw [hemp]
    simp only [zeckVal, sum_empty]
    decide
  · exact zeckVal_lt_fib_of_le H S hS (fun j hj => Nat.lt_succ_iff.mp (hlt j hj))

lemma zeckVal_lt_of_max_diff {S₁ S₂ : Finset ℕ} (h₁ : IsZeck S₁)
    (k : ℕ) (hk₁ : k ∉ S₁) (hk₂ : k ∈ S₂)
    (hhi : ∀ j, k < j → (j ∈ S₁ ↔ j ∈ S₂)) :
    zeckVal S₁ < zeckVal S₂ := by
  have split : ∀ S : Finset ℕ,
      zeckVal S = zeckVal (S.filter (k < ·)) + zeckVal (S.filter (fun j => ¬ k < j)) := by
    intro S
    unfold zeckVal
    exact (Finset.sum_filter_add_sum_filter_not S (k < ·) (fun j => Nat.fib (j + 2))).symm
  have hfeq : S₁.filter (k < ·) = S₂.filter (k < ·) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun ⟨hj, hkj⟩ => ⟨(hhi j hkj).mp hj, hkj⟩,
           fun ⟨hj, hkj⟩ => ⟨(hhi j hkj).mpr hj, hkj⟩⟩
  have hlo₁ : zeckVal (S₁.filter (fun j => ¬ k < j)) < Nat.fib (k + 2) := by
    apply zeckVal_lt_fib_of_lt (isZeck_subset h₁ (filter_subset _ _))
    intro j hj
    rw [mem_filter] at hj
    have hne : j ≠ k := fun h => hk₁ (h ▸ hj.1)
    omega
  have hlo₂ : Nat.fib (k + 2) ≤ zeckVal (S₂.filter (fun j => ¬ k < j)) := by
    apply fib_le_zeckVal
    rw [mem_filter]
    exact ⟨hk₂, Nat.lt_irrefl k⟩
  rw [split S₁, split S₂, hfeq]
  omega

lemma zeckVal_injective {S₁ S₂ : Finset ℕ} (h₁ : IsZeck S₁) (h₂ : IsZeck S₂)
    (heq : zeckVal S₁ = zeckVal S₂) : S₁ = S₂ := by
  by_contra hne
  have hD : (symmDiff S₁ S₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (symmDiff_eq_bot.mp h)
  set k := (symmDiff S₁ S₂).max' hD
  have hkD : k ∈ symmDiff S₁ S₂ := Finset.max'_mem _ hD
  have hhi : ∀ j, k < j → (j ∈ S₁ ↔ j ∈ S₂) := by
    intro j hkj
    have hjnot : j ∉ symmDiff S₁ S₂ := fun hj =>
      Nat.not_lt.mpr (Finset.le_max' _ j hj) hkj
    rw [Finset.mem_symmDiff] at hjnot
    tauto
  rw [Finset.mem_symmDiff] at hkD
  rcases hkD with ⟨hk₁, hk₂⟩ | ⟨hk₂, hk₁⟩
  · have hlt := zeckVal_lt_of_max_diff h₂ k hk₂ hk₁ (fun j hkj => (hhi j hkj).symm)
    omega
  · have hlt := zeckVal_lt_of_max_diff h₁ k hk₁ hk₂ hhi
    omega

lemma exists_zeck (m : ℕ) : ∃ S : Finset ℕ, IsZeck S ∧ zeckVal S = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨∅, fun _ h => absurd h (notMem_empty _), by simp [zeckVal]⟩
    · have hex : ∃ r, m < Nat.fib (r + 2) := ⟨m, lt_fib_add_two m⟩
      set r := Nat.find hex
      have hr_lt : m < Nat.fib (r + 2) := Nat.find_spec hex
      have hr_pos : 0 < r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        have hlt0 : m < Nat.fib (0 + 2) := hr0 ▸ hr_lt
        have hf2 : Nat.fib (0 + 2) = 1 := rfl
        omega
      set k := r - 1
      have hfk_le : Nat.fib (k + 2) ≤ m := by
        have hnot := Nat.find_min hex (m := k) (by omega)
        omega
      have hfk_lt : m < Nat.fib (k + 3) := by
        have heq : r + 2 = k + 3 := by omega
        rw [← heq]
        exact hr_lt
      set m' := m - Nat.fib (k + 2)
      have hm'_lt : m' < m := by
        have hpos := fib_add_two_pos k
        omega
      obtain ⟨S', hS', hval'⟩ := ih m' hm'_lt
      have hm'_lt_fib : m' < Nat.fib (k + 1) := by
        have hfib : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
          simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
        omega
      have hS'_lt : ∀ j ∈ S', j + 1 < k := by
        intro j hj
        have hfj : Nat.fib (j + 2) ≤ m' := hval' ▸ fib_le_zeckVal hj
        have hlt_fib : Nat.fib (j + 2) < Nat.fib (k + 1) := lt_of_le_of_lt hfj hm'_lt_fib
        by_contra hge
        have hle_idx : k + 1 ≤ j + 2 := by omega
        have hmono : Nat.fib (k + 1) ≤ Nat.fib (j + 2) := Nat.fib_mono hle_idx
        omega
      have hk_not : k ∉ S' := fun hk => by have := hS'_lt k hk; omega
      refine ⟨insert k S', ?_, ?_⟩
      · intro j hj
        rw [mem_insert] at hj
        rcases hj with rfl | hj'
        · intro hk1
          rw [mem_insert] at hk1
          rcases hk1 with h1 | hk1'
          · omega
          · have := hS'_lt (k + 1) hk1'; omega
        · intro hj1
          rw [mem_insert] at hj1
          rcases hj1 with h1 | hj1'
          · have := hS'_lt j hj'; omega
          · exact hS' j hj' hj1'
      · unfold zeckVal
        rw [Finset.sum_insert hk_not]
        change Nat.fib (k + 2) + zeckVal S' = m
        rw [hval']
        omega

/-- The unique Zeckendorf support of `m : ℕ`. -/
noncomputable def zeck (m : ℕ) : Finset ℕ :=
  Classical.choose (exists_zeck m)

lemma isZeck_zeck (m : ℕ) : IsZeck (zeck m) :=
  (Classical.choose_spec (exists_zeck m)).1

lemma zeckVal_zeck (m : ℕ) : zeckVal (zeck m) = m :=
  (Classical.choose_spec (exists_zeck m)).2

lemma zeck_zeckVal {S : Finset ℕ} (hS : IsZeck S) : zeck (zeckVal S) = S :=
  zeckVal_injective (isZeck_zeck _) hS (zeckVal_zeck _)

lemma zeck_injective : Function.Injective zeck := by
  intro m₁ m₂ h
  have := congrArg zeckVal h
  simpa [zeckVal_zeck] using this

lemma zeck_zero : zeck 0 = ∅ :=
  zeck_zeckVal (S := ∅) (fun _ h => absurd h (notMem_empty _))

lemma zeck_nonempty {m : ℕ} (hm : 0 < m) : (zeck m).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := zeckVal_zeck m
  rw [h] at this
  simp [zeckVal] at this
  omega

/-- The maximum bit index `max Z(m)` for `m > 0` (and `0` for `m = 0`). -/
noncomputable def maxBit (m : ℕ) : ℕ :=
  if h : (zeck m).Nonempty then (zeck m).max' h else 0

lemma maxBit_mem {m : ℕ} (hm : 0 < m) : maxBit m ∈ zeck m := by
  unfold maxBit
  rw [dif_pos (zeck_nonempty hm)]
  exact Finset.max'_mem _ _

lemma le_maxBit {m j : ℕ} (hj : j ∈ zeck m) : j ≤ maxBit m := by
  unfold maxBit
  have hne : (zeck m).Nonempty := ⟨j, hj⟩
  rw [dif_pos hne]
  exact Finset.le_max' _ j hj

lemma maxBit_le_iff {m H : ℕ} (hm : 0 < m) :
    maxBit m ≤ H ↔ ∀ j ∈ zeck m, j ≤ H := by
  unfold maxBit
  rw [dif_pos (zeck_nonempty hm)]
  exact Finset.max'_le_iff _ _

lemma fib_le_of_maxBit {m : ℕ} (hm : 0 < m) : Nat.fib (maxBit m + 2) ≤ m := by
  have := fib_le_zeckVal (maxBit_mem hm)
  rwa [zeckVal_zeck] at this

lemma lt_fib_of_maxBit {m : ℕ} : m < Nat.fib (maxBit m + 3) := by
  have h := zeckVal_lt_fib_of_le (maxBit m) (zeck m) (isZeck_zeck m) (fun j hj => le_maxBit hj)
  rwa [zeckVal_zeck] at h

/-- **Lemma 1 (Max-bit characterization):** For `m > 0`, `maxBit m = H` iff
`F_{H+2} ≤ m < F_{H+3}`. -/
theorem maxBit_eq_iff {m H : ℕ} (hm : 0 < m) :
    maxBit m = H ↔ Nat.fib (H + 2) ≤ m ∧ m < Nat.fib (H + 3) := by
  constructor
  · rintro rfl
    exact ⟨fib_le_of_maxBit hm, lt_fib_of_maxBit⟩
  · rintro ⟨hlo, hhi⟩
    have h1 : maxBit m ≤ H := by
      by_contra hgt
      have hfm : Nat.fib (H + 3) ≤ Nat.fib (maxBit m + 2) := Nat.fib_mono (by omega)
      have := fib_le_of_maxBit hm
      omega
    have h2 : H ≤ maxBit m := by
      by_contra hlt
      have hfm : Nat.fib (maxBit m + 3) ≤ Nat.fib (H + 2) := Nat.fib_mono (by omega)
      have := lt_fib_of_maxBit (m := m)
      omega
    omega

lemma maxBit_le_of_lt_fib {m H : ℕ} (hm : 0 < m) (hlt : m < Nat.fib (H + 3)) :
    maxBit m ≤ H := by
  by_contra hgt
  have hfm : Nat.fib (H + 3) ≤ Nat.fib (maxBit m + 2) := Nat.fib_mono (by omega)
  have := fib_le_of_maxBit hm
  omega

lemma le_maxBit_of_fib_le {m H : ℕ} (hge : Nat.fib (H + 2) ≤ m) :
    H ≤ maxBit m := by
  by_contra hlt
  have hfm : Nat.fib (maxBit m + 3) ≤ Nat.fib (H + 2) := Nat.fib_mono (by omega)
  have := lt_fib_of_maxBit (m := m)
  omega

private lemma sum_two_pow_range_lt (k : ℕ) : ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- Strict order-preservation of the Fibbinary encoding `m ↦ ∑_{j ∈ Z(m)} 2^j` (Lemma 1). -/
theorem fibbin_strictMono : StrictMono (fun m => binVal (zeck m)) := by
  intro m₁ m₂ hlt
  have hne : zeck m₁ ≠ zeck m₂ := fun h => _root_.ne_of_lt hlt (zeck_injective h)
  have hD : (symmDiff (zeck m₁) (zeck m₂)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    exact hne (symmDiff_eq_bot.mp h)
  set k := (symmDiff (zeck m₁) (zeck m₂)).max' hD
  have hkD : k ∈ symmDiff (zeck m₁) (zeck m₂) := Finset.max'_mem _ hD
  have hhi : ∀ j, k < j → (j ∈ zeck m₁ ↔ j ∈ zeck m₂) := by
    intro j hkj
    have hjnot : j ∉ symmDiff (zeck m₁) (zeck m₂) := fun hj =>
      Nat.not_lt.mpr (Finset.le_max' _ j hj) hkj
    rw [Finset.mem_symmDiff] at hjnot
    tauto
  rw [Finset.mem_symmDiff] at hkD
  rcases hkD with ⟨hk₁, hk₂⟩ | ⟨hk₂, hk₁⟩
  · exfalso
    have hrev := zeckVal_lt_of_max_diff (isZeck_zeck m₂) k hk₂ hk₁
      (fun j hkj => (hhi j hkj).symm)
    rw [zeckVal_zeck, zeckVal_zeck] at hrev
    omega
  · have split : ∀ S : Finset ℕ,
        binVal S = binVal (S.filter (k < ·)) + binVal (S.filter (fun j => ¬ k < j)) := by
      intro S
      unfold binVal
      exact (Finset.sum_filter_add_sum_filter_not S (k < ·) (fun j => 2 ^ j)).symm
    have hfeq : (zeck m₁).filter (k < ·) = (zeck m₂).filter (k < ·) := by
      ext j
      simp only [mem_filter]
      exact ⟨fun ⟨hj, hkj⟩ => ⟨(hhi j hkj).mp hj, hkj⟩,
             fun ⟨hj, hkj⟩ => ⟨(hhi j hkj).mpr hj, hkj⟩⟩
    have hlo₁ : binVal ((zeck m₁).filter (fun j => ¬ k < j)) < 2 ^ k := by
      unfold binVal
      have hsub : (zeck m₁).filter (fun j => ¬ k < j) ⊆ Finset.range k := by
        intro j hj
        rw [mem_filter] at hj
        rw [mem_range]
        have hne' : j ≠ k := fun h => hk₁ (h ▸ hj.1)
        omega
      calc
        ∑ j ∈ (zeck m₁).filter (fun j => ¬ k < j), 2 ^ j
            ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
              Finset.sum_le_sum_of_subset hsub
        _ < 2 ^ k := sum_two_pow_range_lt k
    have hlo₂ : 2 ^ k ≤ binVal ((zeck m₂).filter (fun j => ¬ k < j)) := by
      unfold binVal
      apply Finset.single_le_sum (f := fun j => 2 ^ j) (fun _ _ => Nat.zero_le _)
      rw [mem_filter]
      exact ⟨hk₂, Nat.lt_irrefl k⟩
    dsimp only
    rw [split (zeck m₁), split (zeck m₂), hfeq]
    omega

/-- Zeckendorf expansion of a two-term Fibonacci sum `F_{t+2} + F_{u+2}` with `u + 2 ≤ t`. -/
lemma zeck_pair {u t : ℕ} (hut : u + 2 ≤ t) :
    zeck (Nat.fib (t + 2) + Nat.fib (u + 2)) = ({u, t} : Finset ℕ) := by
  have hS : IsZeck ({u, t} : Finset ℕ) := by
    intro j hj hj1
    simp only [mem_insert, mem_singleton] at hj hj1
    omega
  have hval : zeckVal ({u, t} : Finset ℕ) = Nat.fib (t + 2) + Nat.fib (u + 2) := by
    unfold zeckVal
    rw [Finset.sum_pair (by omega)]
    omega
  rw [← hval]
  exact zeck_zeckVal hS

lemma fib_pair_lt {u t : ℕ} (hut : u + 2 ≤ t) :
    Nat.fib (t + 2) + Nat.fib (u + 2) < Nat.fib (t + 3) := by
  have h1 : Nat.fib (t + 3) = Nat.fib (t + 1) + Nat.fib (t + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := t + 1)
  have h2 : Nat.fib (u + 2) < Nat.fib (t + 1) := by
    have : Nat.fib (u + 2) ≤ Nat.fib t := Nat.fib_mono (by omega)
    have : Nat.fib t < Nat.fib (t + 1) := by
      have ht : t = (t - 2) + 2 := by omega
      rw [ht]
      exact fib_add_two_lt_succ (t - 2)
    omega
  omega

/-! ## Section 2: Infinite Extendability and Greedy Definition of A370630 -/

/-- Lemma 2(1): From any finite set `used` and positive `prev`, there exists an unused
positive integer `x` whose Zeckendorf support shares exactly one element with `zeck prev`. -/
lemma exists_next (used : Finset ℕ) (prev : ℕ) (hprev : 0 < prev) :
    ∃ x, 0 < x ∧ x ∉ used ∧ (zeck prev ∩ zeck x).card = 1 := by
  set j := maxBit prev
  have hj : j ∈ zeck prev := maxBit_mem hprev
  set K := max j (used.sup maxBit)
  set t := K + 2
  have hjt : j + 2 ≤ t := by omega
  set x := Nat.fib (t + 2) + Nat.fib (j + 2)
  refine ⟨x, by have := fib_add_two_pos t; omega, ?_, ?_⟩
  · intro hx
    have hle : maxBit x ≤ K := le_trans (Finset.le_sup (f := maxBit) hx) (le_max_right _ _)
    have hzx : zeck x = {j, t} := zeck_pair hjt
    have ht_le : t ≤ maxBit x := le_maxBit (by rw [hzx]; simp)
    omega
  · rw [zeck_pair hjt]
    have ht_not : t ∉ zeck prev := fun ht => by
      have := le_maxBit ht
      omega
    have hinter : zeck prev ∩ ({j, t} : Finset ℕ) = {j} := by
      ext i
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi, rfl | rfl⟩
        · rfl
        · exact absurd hi ht_not
      · rintro rfl
        exact ⟨hj, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]

/-- Greedy next term given `used` and `prev > 0`. -/
noncomputable def nextTerm (used : Finset ℕ) (prev : ℕ) (hprev : 0 < prev) : ℕ :=
  Nat.find (exists_next used prev hprev)

/-- State `(a(n), {a(0), ..., a(n)})` of the greedy sequence starting from `x₀ > 0`. -/
noncomputable def seqState (x₀ : ℕ) (hx₀ : 0 < x₀) : ℕ → { p : ℕ × Finset ℕ // 0 < p.1 }
  | 0 => ⟨(x₀, {x₀}), hx₀⟩
  | n + 1 =>
    let st := seqState x₀ hx₀ n
    let x := nextTerm st.1.2 st.1.1 st.2
    ⟨(x, insert x st.1.2), (Nat.find_spec (exists_next st.1.2 st.1.1 st.2)).1⟩

/-- The 0-indexed greedy sequence starting at `x₀ > 0`. -/
noncomputable def seqFrom (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) : ℕ :=
  (seqState x₀ hx₀ n).1.1

/-- OEIS A370630 (1-indexed: `a370630 1 = 1, a370630 2 = 4, a370630 3 = 3, ...`). -/
noncomputable def a370630 (n : ℕ) : ℕ :=
  seqFrom 1 one_pos (n - 1)

lemma seqFrom_zero (x₀ : ℕ) (hx₀ : 0 < x₀) : seqFrom x₀ hx₀ 0 = x₀ := rfl

lemma seqFrom_pos (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) : 0 < seqFrom x₀ hx₀ n :=
  (seqState x₀ hx₀ n).2

lemma seqState_used (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) :
    (seqState x₀ hx₀ n).1.2 = (Finset.range (n + 1)).image (seqFrom x₀ hx₀) := by
  induction n with
  | zero =>
    ext y
    simp [seqState, seqFrom]
  | succ n ih =>
    rw [Finset.range_add_one, Finset.image_insert, ← ih]
    rfl

lemma seqFrom_succ_spec (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) :
    0 < seqFrom x₀ hx₀ (n + 1) ∧
    seqFrom x₀ hx₀ (n + 1) ∉ (Finset.range (n + 1)).image (seqFrom x₀ hx₀) ∧
    (zeck (seqFrom x₀ hx₀ n) ∩ zeck (seqFrom x₀ hx₀ (n + 1))).card = 1 := by
  have h := Nat.find_spec (exists_next (seqState x₀ hx₀ n).1.2 (seqState x₀ hx₀ n).1.1
    (seqState x₀ hx₀ n).2)
  change 0 < seqFrom x₀ hx₀ (n + 1) ∧
    seqFrom x₀ hx₀ (n + 1) ∉ (seqState x₀ hx₀ n).1.2 ∧
    (zeck (seqFrom x₀ hx₀ n) ∩ zeck (seqFrom x₀ hx₀ (n + 1))).card = 1 at h
  rwa [seqState_used] at h

lemma seqFrom_adj (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) :
    (zeck (seqFrom x₀ hx₀ n) ∩ zeck (seqFrom x₀ hx₀ (n + 1))).card = 1 :=
  (seqFrom_succ_spec x₀ hx₀ n).2.2

lemma seqFrom_ne_prev {x₀ : ℕ} {hx₀ : 0 < x₀} {i n : ℕ} (h : i < n) :
    seqFrom x₀ hx₀ n ≠ seqFrom x₀ hx₀ i := by
  rcases n with _ | m
  · omega
  · intro heq
    have hnot := (seqFrom_succ_spec x₀ hx₀ m).2.1
    apply hnot
    rw [heq]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))

lemma seqFrom_injective (x₀ : ℕ) (hx₀ : 0 < x₀) : Function.Injective (seqFrom x₀ hx₀) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij.symm (seqFrom_ne_prev hlt)
  · rfl
  · exact absurd hij (seqFrom_ne_prev hgt)

/-- Greedy minimality: any unused positive candidate `x` sharing one Zeckendorf term with
`seqFrom x₀ hx₀ n` bounds `seqFrom x₀ hx₀ (n + 1)` from above. -/
lemma seqFrom_le_of_valid {x₀ : ℕ} {hx₀ : 0 < x₀} {n x : ℕ}
    (hx : 0 < x)
    (hunused : ∀ i ≤ n, seqFrom x₀ hx₀ i ≠ x)
    (hadj : (zeck (seqFrom x₀ hx₀ n) ∩ zeck x).card = 1) :
    seqFrom x₀ hx₀ (n + 1) ≤ x := by
  apply Nat.find_min'
  refine ⟨hx, ?_, hadj⟩
  rw [seqState_used]
  intro hmem
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨i, hi, heq⟩
  rw [Finset.mem_range] at hi
  exact hunused i (by omega) heq

/-- Running maximum bit `K_n = max_{i ≤ n} maxBit (a i)`. -/
noncomputable def maxBitUpTo (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun i => maxBit (f i))

lemma maxBit_le_maxBitUpTo (f : ℕ → ℕ) {i n : ℕ} (hi : i ≤ n) :
    maxBit (f i) ≤ maxBitUpTo f n :=
  Finset.le_sup (f := fun j => maxBit (f j)) (Finset.mem_range.mpr (by omega))

lemma maxBitUpTo_mono (f : ℕ → ℕ) : Monotone (maxBitUpTo f) := by
  intro m n hmn
  exact Finset.sup_mono (Finset.range_mono (by omega))

/-- Lemma 2(3): The running maximum bit increases by at most `2` per step. -/
theorem maxBitUpTo_succ_le (x₀ : ℕ) (hx₀ : 0 < x₀) (n : ℕ) :
    maxBitUpTo (seqFrom x₀ hx₀) (n + 1) ≤ maxBitUpTo (seqFrom x₀ hx₀) n + 2 := by
  set f := seqFrom x₀ hx₀
  set K := maxBitUpTo f n
  set j := maxBit (f n)
  have hj_mem : j ∈ zeck (f n) := maxBit_mem (seqFrom_pos x₀ hx₀ n)
  have hj_le : j ≤ K := maxBit_le_maxBitUpTo f (le_refl n)
  set t := K + 2
  have hjt : j + 2 ≤ t := by omega
  set w := Nat.fib (t + 2) + Nat.fib (j + 2)
  have hw_pos : 0 < w := by have := fib_add_two_pos t; omega
  have hw_unused : ∀ i ≤ n, f i ≠ w := by
    intro i hi heq
    have hle : maxBit (f i) ≤ K := maxBit_le_maxBitUpTo f hi
    have hzw : zeck w = {j, t} := zeck_pair hjt
    have ht_le : t ≤ maxBit w := le_maxBit (by rw [hzw]; simp)
    rw [heq] at hle
    omega
  have hw_adj : (zeck (f n) ∩ zeck w).card = 1 := by
    rw [zeck_pair hjt]
    have ht_not : t ∉ zeck (f n) := fun ht => by
      have := le_maxBit ht
      omega
    have hinter : zeck (f n) ∩ ({j, t} : Finset ℕ) = {j} := by
      ext i
      simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hi, rfl | rfl⟩
        · rfl
        · exact absurd hi ht_not
      · rintro rfl
        exact ⟨hj_mem, Or.inl rfl⟩
    rw [hinter, Finset.card_singleton]
  have hle_w : f (n + 1) ≤ w := seqFrom_le_of_valid hw_pos hw_unused hw_adj
  have hlt_fib : f (n + 1) < Nat.fib (t + 3) := lt_of_le_of_lt hle_w (fib_pair_lt hjt)
  have hmb : maxBit (f (n + 1)) ≤ K + 2 :=
    maxBit_le_of_lt_fib (seqFrom_pos x₀ hx₀ (n + 1)) hlt_fib
  unfold maxBitUpTo
  rw [Finset.range_add_one, Finset.sup_insert]
  exact sup_le hmb (Nat.le_add_right K 2)

/-! ## Section 3: Theorem 1 — A370630 Is a Permutation of the Positive Integers -/

/-- Helper: an injective function `ℕ → ℕ` eventually stays strictly above any bound `C`. -/
lemma eventually_gt_of_injective {f : ℕ → ℕ} (hf : Function.Injective f) (C : ℕ) :
    ∃ N, ∀ n ≥ N, C < f n := by
  have hfin : {n : ℕ | f n ≤ C}.Finite :=
    (Set.finite_le_nat C).preimage hf.injOn
  rcases hfin.bddAbove with ⟨B, hB⟩
  refine ⟨B + 1, fun n hn => ?_⟩
  by_contra hle
  have hmem : n ∈ {k : ℕ | f k ≤ C} := Nat.not_lt.mp hle
  have : n ≤ B := hB hmem
  omega

/-- **Theorem 1:** Starting from any positive integer `x₀`, the greedy sequence `seqFrom x₀ hx₀`
hits every positive integer `M`. -/
theorem seqFrom_surjective (x₀ : ℕ) (hx₀ : 0 < x₀) :
    ∀ M : ℕ, 0 < M → ∃ n : ℕ, seqFrom x₀ hx₀ n = M := by
  set f := seqFrom x₀ hx₀
  have hfinj : Function.Injective f := seqFrom_injective x₀ hx₀
  intro M hM
  by_contra hmiss
  push Not at hmiss
  set S := zeck M
  have hS_ne : S.Nonempty := zeck_nonempty hM
  set s_max := maxBit M
  -- Step 1: Eventually f (n + 1) > M, hence |Z(f n) ∩ S| ≠ 1 for all n ≥ N₁.
  have hshift_inj : Function.Injective (fun n => f (n + 1)) :=
    hfinj.comp Nat.succ_injective
  obtain ⟨N₁, hN₁⟩ := eventually_gt_of_injective hshift_inj M
  have hno1 : ∀ n ≥ N₁, (zeck (f n) ∩ S).card ≠ 1 := by
    intro n hn hcard
    have hle : f (n + 1) ≤ M :=
      seqFrom_le_of_valid hM (fun i _ => hmiss i) hcard
    have hgt := hN₁ n hn
    omega
  -- Step 2: Construct the infinite forbidden pool y(u, t) = F_{t+2} + F_{u+2}.
  set B := max (s_max + 2) (1 + (Finset.range N₁).sup (fun m => maxBit (f m)))
  have hforb : ∀ u ∈ S, ∀ t ≥ B, ∀ m : ℕ, f m ≠ Nat.fib (t + 2) + Nat.fib (u + 2) := by
    intro u hu t ht m heq
    have hu_le : u ≤ s_max := le_maxBit hu
    have hut : u + 2 ≤ t := by omega
    have hzy : zeck (Nat.fib (t + 2) + Nat.fib (u + 2)) = {u, t} := zeck_pair hut
    by_cases hm : m < N₁
    · have hle_sup : maxBit (f m) ≤ (Finset.range N₁).sup (fun k => maxBit (f k)) :=
        Finset.le_sup (f := fun k => maxBit (f k)) (Finset.mem_range.mpr hm)
      have ht_le : t ≤ maxBit (f m) := by
        rw [heq]
        exact le_maxBit (by rw [hzy]; simp)
      omega
    · have hm_ge : N₁ ≤ m := Nat.not_lt.mp hm
      have ht_notS : t ∉ S := fun htS => by
        have := le_maxBit htS
        omega
      have hinter : zeck (f m) ∩ S = {u} := by
        rw [heq, hzy]
        ext i
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hiS⟩
          · rfl
          · exact absurd hiS ht_notS
        · rintro rfl
          exact ⟨Or.inl rfl, hu⟩
      have hcard : (zeck (f m) ∩ S).card = 1 := by rw [hinter, Finset.card_singleton]
      exact hno1 m hm_ge hcard
  -- Step 3: Eventually f n ≥ F_{B+3}, so maxBit (f n) ≥ B + 1 for all n ≥ N₂.
  obtain ⟨N₂', hN₂'⟩ := eventually_gt_of_injective hfinj (Nat.fib (B + 3))
  set N₂ := max N₁ N₂'
  have hge_B1 : ∀ n ≥ N₂, B + 1 ≤ maxBit (f n) := by
    intro n hn
    have hgt : Nat.fib (B + 3) < f n := hN₂' n (le_trans (le_max_right _ _) hn)
    exact le_maxBit_of_fib_le (le_of_lt hgt)
  -- Step 4: For all n ≥ N₂, maxBit (f (n + 1)) ≤ maxBit (f n).
  have hdecr : ∀ n ≥ N₂, maxBit (f (n + 1)) ≤ maxBit (f n) := by
    intro n hn
    set H := maxBit (f n)
    have hH_ge : B + 1 ≤ H := hge_B1 n hn
    have hH_mem : H ∈ zeck (f n) := maxBit_mem (seqFrom_pos x₀ hx₀ n)
    by_cases hdisj : Disjoint (zeck (f n)) S
    · -- Case A: Z(f n) ∩ S = ∅. Use y(u, H).
      obtain ⟨u, hu⟩ := hS_ne
      have hu_le : u ≤ s_max := le_maxBit hu
      have huH : u + 2 ≤ H := by omega
      set y := Nat.fib (H + 2) + Nat.fib (u + 2)
      have hy_pos : 0 < y := by have := fib_add_two_pos H; omega
      have hy_unused : ∀ i ≤ n, f i ≠ y := fun i _ => hforb u hu H (by omega) i
      have hu_not : u ∉ zeck (f n) := Finset.disjoint_right.mp hdisj hu
      have hy_adj : (zeck (f n) ∩ zeck y).card = 1 := by
        rw [zeck_pair huH]
        have hinter : zeck (f n) ∩ ({u, H} : Finset ℕ) = {H} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · exact absurd hi hu_not
            · rfl
          · rintro rfl
            exact ⟨hH_mem, Or.inr rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle_y : f (n + 1) ≤ y := seqFrom_le_of_valid hy_pos hy_unused hy_adj
      exact maxBit_le_of_lt_fib (seqFrom_pos x₀ hx₀ (n + 1))
        (lt_of_le_of_lt hle_y (fib_pair_lt huH))
    · -- Case B: Z(f n) ∩ S ≠ ∅. Use y(u, H - 1) and Zeckendorf no-adjacent-1s!
      rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨u, hu_fn, hu_S⟩ := hdisj
      have hu_le : u ≤ s_max := le_maxBit hu_S
      set t := H - 1
      have ht_ge : B ≤ t := by omega
      have hut : u + 2 ≤ t := by omega
      set y := Nat.fib (t + 2) + Nat.fib (u + 2)
      have hy_pos : 0 < y := by have := fib_add_two_pos t; omega
      have hy_unused : ∀ i ≤ n, f i ≠ y := fun i _ => hforb u hu_S t ht_ge i
      -- Key Zeckendorf property: H ∈ zeck (f n) implies H - 1 ∉ zeck (f n).
      have ht_not : t ∉ zeck (f n) := by
        intro ht_mem
        have hstep : t + 1 = H := by omega
        exact isZeck_zeck (f n) t ht_mem (hstep ▸ hH_mem)
      have hy_adj : (zeck (f n) ∩ zeck y).card = 1 := by
        rw [zeck_pair hut]
        have hinter : zeck (f n) ∩ ({u, t} : Finset ℕ) = {u} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · rfl
            · exact absurd hi ht_not
          · rintro rfl
            exact ⟨hu_fn, Or.inl rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle_y : f (n + 1) ≤ y := seqFrom_le_of_valid hy_pos hy_unused hy_adj
      have hmb_le : maxBit (f (n + 1)) ≤ t :=
        maxBit_le_of_lt_fib (seqFrom_pos x₀ hx₀ (n + 1))
          (lt_of_le_of_lt hle_y (fib_pair_lt hut))
      omega
  -- Step 5: Induction traps all f (N₂ + k) in the finite set range (F_{H₂ + 3}).
  set H₂ := maxBit (f N₂)
  have htrap : ∀ k : ℕ, maxBit (f (N₂ + k)) ≤ H₂ := by
    intro k
    induction k with
    | zero => simp [H₂]
    | succ k ih =>
      have hstep := hdecr (N₂ + k) (by omega)
      exact le_trans (by simpa [Nat.add_assoc] using hstep) ih
  have hbound : ∀ k : ℕ, f (N₂ + k) < Nat.fib (H₂ + 3) := by
    intro k
    calc
      f (N₂ + k) < Nat.fib (maxBit (f (N₂ + k)) + 3) := lt_fib_of_maxBit
      _ ≤ Nat.fib (H₂ + 3) := Nat.fib_mono (by have := htrap k; omega)
  set C := Nat.fib (H₂ + 3)
  have hcard :
      ((Finset.range (C + 1)).image (fun k => f (N₂ + k))).card ≤ (Finset.range C).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    exact Finset.mem_range.mpr (hbound k)
  have hinj_shift : Function.Injective (fun k => f (N₂ + k)) :=
    hfinj.comp (fun a b h => by omega)
  rw [Finset.card_image_of_injective _ hinj_shift, Finset.card_range, Finset.card_range] at hcard
  omega

/-- **Main Conjecture (OEIS A370630):** `a370630` is a bijection on the positive integers `ℕ+`. -/
theorem a370630_bijective :
    Function.Bijective (fun n : ℕ+ => (⟨a370630 n, seqFrom_pos 1 one_pos (n - 1)⟩ : ℕ+)) := by
  constructor
  · rintro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ h
    have heq : seqFrom 1 one_pos (k₁ - 1) = seqFrom 1 one_pos (k₂ - 1) :=
      congrArg Subtype.val h
    have hsub : k₁ - 1 = k₂ - 1 := seqFrom_injective 1 one_pos heq
    exact Subtype.ext (show k₁ = k₂ by omega)
  · intro m
    obtain ⟨k, hk⟩ := seqFrom_surjective 1 one_pos m.1 m.2
    refine ⟨⟨k + 1, Nat.succ_pos k⟩, Subtype.ext ?_⟩
    simpa [a370630] using hk

/-! ## Section 4: Theorem 2 — Abstract Generalization to Bounded-Run Subset Families -/

/-- A family `W` of nonempty finite subsets of `ℕ`, totally ordered by `le`, satisfying:
- `(O1)` max-dominance (`A ≤ B → max A ≤ max B`) and finite levels;
- `(W1)` `g`-sparse 2-element sets `{u, t} ∈ W` for `u + g ≤ t`;
- `(W2)` bounded top `1`-runs of length `< d` (`H ≥ d - 1 → ∃ t ∈ [H - d + 1, H - 1], t ∉ A`). -/
structure BoundedRunFamily where
  W : Set (Finset ℕ)
  le : Finset ℕ → Finset ℕ → Prop
  nonempty_of_mem : ∀ {A}, A ∈ W → A.Nonempty
  g : ℕ
  d : ℕ
  hg : 1 ≤ g
  hd : 2 ≤ d
  /-- (O1a) Max-dominance: `A ≤ B` implies `max A ≤ max B`. -/
  max_le_of_le : ∀ {A B} (hA : A ∈ W) (hB : B ∈ W),
    le A B → A.max' (nonempty_of_mem hA) ≤ B.max' (nonempty_of_mem hB)
  /-- (O1b) Every principal initial segment `{A ∈ W | A ≤ B}` is finite. -/
  finite_le : ∀ B ∈ W, {A : Finset ℕ | A ∈ W ∧ le A B}.Finite
  /-- (O1c) Every level `{A ∈ W | max A ≤ H}` is finite. -/
  finite_max_le : ∀ H : ℕ, {A : Finset ℕ | ∃ hA : A ∈ W, A.max' (nonempty_of_mem hA) ≤ H}.Finite
  /-- (W1) All 2-element sets with gap ≥ g belong to `W`. -/
  pair_mem : ∀ {u t : ℕ}, u + g ≤ t → ({u, t} : Finset ℕ) ∈ W
  /-- (W2) Any `A ∈ W` with `H = max A ≥ d - 1` has a missing bit in `[H - d + 1, H - 1]`. -/
  gap_near_max : ∀ {A} (hA : A ∈ W),
    d - 1 ≤ A.max' (nonempty_of_mem hA) →
    ∃ t, A.max' (nonempty_of_mem hA) + 1 - d ≤ t ∧
      t < A.max' (nonempty_of_mem hA) ∧ t ∉ A

/-- **Theorem 2:** Any injective sequence `a : ℕ → Finset ℕ` in a `BoundedRunFamily` that
satisfies the greedy minimality rule for `|a n ∩ a (n + 1)| = 1` is surjective onto `W`. -/
theorem BoundedRunFamily.greedy_surjective (F : BoundedRunFamily)
    (a : ℕ → Finset ℕ)
    (hmem : ∀ n, a n ∈ F.W)
    (hinj : Function.Injective a)
    (hgreedy : ∀ n X, X ∈ F.W → (∀ i ≤ n, a i ≠ X) → (a n ∩ X).card = 1 → F.le (a (n + 1)) X) :
    ∀ M ∈ F.W, ∃ n, a n = M := by
  intro M hM
  by_contra hmiss
  push Not at hmiss
  have hM_ne : M.Nonempty := F.nonempty_of_mem hM
  set s_max := M.max' hM_ne
  -- Step 1: Only finitely many n have a (n + 1) ≤ M.
  have hfin1 : {n : ℕ | F.le (a (n + 1)) M}.Finite := by
    have hsub : {n : ℕ | F.le (a (n + 1)) M} ⊆
        (fun n => a (n + 1)) ⁻¹' {A : Finset ℕ | A ∈ F.W ∧ F.le A M} :=
      fun n hn => ⟨hmem (n + 1), hn⟩
    exact ((F.finite_le M hM).preimage (hinj.comp Nat.succ_injective).injOn).subset hsub
  rcases hfin1.bddAbove with ⟨N₁', hN₁'⟩
  set N₁ := N₁' + 1
  have hno1 : ∀ n ≥ N₁, (a n ∩ M).card ≠ 1 := by
    intro n hn hcard
    have hle := hgreedy n M hM (fun i _ => hmiss i) hcard
    have : n ≤ N₁' := hN₁' hle
    omega
  -- Step 2: Forbidden pool {u, t} for u ∈ M, t ≥ B.
  let maxA : ℕ → ℕ := fun m => (a m).max' (F.nonempty_of_mem (hmem m))
  set B := max (s_max + F.g) (1 + (Finset.range N₁).sup maxA)
  have hforb : ∀ u ∈ M, ∀ t ≥ B, ∀ m, a m ≠ ({u, t} : Finset ℕ) := by
    intro u hu t ht m heq
    have hu_le : u ≤ s_max := Finset.le_max' M u hu
    by_cases hm : m < N₁
    · have hle_sup : maxA m ≤ (Finset.range N₁).sup maxA :=
        Finset.le_sup (f := maxA) (Finset.mem_range.mpr hm)
      have ht_le : t ≤ maxA m := by
        have ht_in : t ∈ a m := by rw [heq]; simp
        exact Finset.le_max' (a m) t ht_in
      omega
    · have hm_ge : N₁ ≤ m := Nat.not_lt.mp hm
      have ht_notM : t ∉ M := fun htM => by
        have := Finset.le_max' M t htM
        have := F.hg
        omega
      have hinter : a m ∩ M = {u} := by
        rw [heq]
        ext i
        simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hiM⟩
          · rfl
          · exact absurd hiM ht_notM
        · rintro rfl
          exact ⟨Or.inl rfl, hu⟩
      exact hno1 m hm_ge (by rw [hinter, Finset.card_singleton])
  -- Step 3: Eventually maxA n ≥ B + F.d - 1.
  have hfin2 : {n : ℕ | maxA n ≤ B + F.d - 2}.Finite := by
    have hsub : {n : ℕ | maxA n ≤ B + F.d - 2} ⊆
        a ⁻¹' {A : Finset ℕ | ∃ hA : A ∈ F.W, A.max' (F.nonempty_of_mem hA) ≤ B + F.d - 2} :=
      fun n hn => ⟨hmem n, hn⟩
    exact ((F.finite_max_le (B + F.d - 2)).preimage hinj.injOn).subset hsub
  rcases hfin2.bddAbove with ⟨N₂', hN₂'⟩
  set N₂ := max N₁ (N₂' + 1)
  have hge_Bd : ∀ n ≥ N₂, B + F.d - 1 ≤ maxA n := by
    intro n hn
    by_contra hlt
    have hle : maxA n ≤ B + F.d - 2 := by have := F.hd; omega
    have : n ≤ N₂' := hN₂' hle
    omega
  -- Step 4: For all n ≥ N₂, maxA (n + 1) ≤ maxA n.
  have hdecr : ∀ n ≥ N₂, maxA (n + 1) ≤ maxA n := by
    intro n hn
    set H := maxA n
    have hHeq : (a n).max' (F.nonempty_of_mem (hmem n)) = H := rfl
    have hH_ge : B + F.d - 1 ≤ H := hge_Bd n hn
    have hH_mem : H ∈ a n := Finset.max'_mem (a n) (F.nonempty_of_mem (hmem n))
    have hd2 := F.hd
    have hg1 := F.hg
    by_cases hdisj : Disjoint (a n) M
    · obtain ⟨u, hu⟩ := hM_ne
      have hu_le : u ≤ s_max := Finset.le_max' M u hu
      have huH : u + F.g ≤ H := by omega
      have hY_mem : ({u, H} : Finset ℕ) ∈ F.W := F.pair_mem huH
      have hu_not : u ∉ a n := Finset.disjoint_right.mp hdisj hu
      have hcard : (a n ∩ ({u, H} : Finset ℕ)).card = 1 := by
        have hinter : a n ∩ ({u, H} : Finset ℕ) = {H} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · exact absurd hi hu_not
            · rfl
          · rintro rfl
            exact ⟨hH_mem, Or.inr rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle := hgreedy n {u, H} hY_mem (fun i _ => hforb u hu H (by omega) i) hcard
      have hmax_le := F.max_le_of_le (hmem (n + 1)) hY_mem hle
      have hmaxY : ({u, H} : Finset ℕ).max' (F.nonempty_of_mem hY_mem) ≤ H := by
        rw [Finset.max'_le_iff]
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      exact le_trans hmax_le hmaxY
    · rw [Finset.not_disjoint_iff] at hdisj
      obtain ⟨u, hu_an, hu_M⟩ := hdisj
      have hu_le : u ≤ s_max := Finset.le_max' M u hu_M
      have hgap_hyp : F.d - 1 ≤ (a n).max' (F.nonempty_of_mem (hmem n)) := by
        rw [hHeq]; omega
      obtain ⟨t, ht_lo, ht_hi, ht_not⟩ := F.gap_near_max (hmem n) hgap_hyp
      rw [hHeq] at ht_lo ht_hi
      have ht_geB : B ≤ t := by omega
      have hut : u + F.g ≤ t := by omega
      have hY_mem : ({u, t} : Finset ℕ) ∈ F.W := F.pair_mem hut
      have hcard : (a n ∩ ({u, t} : Finset ℕ)).card = 1 := by
        have hinter : a n ∩ ({u, t} : Finset ℕ) = {u} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · rfl
            · exact absurd hi ht_not
          · rintro rfl
            exact ⟨hu_an, Or.inl rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle := hgreedy n {u, t} hY_mem (fun i _ => hforb u hu_M t ht_geB i) hcard
      have hmax_le := F.max_le_of_le (hmem (n + 1)) hY_mem hle
      have hmaxY : ({u, t} : Finset ℕ).max' (F.nonempty_of_mem hY_mem) ≤ t := by
        rw [Finset.max'_le_iff]
        intro j hj
        simp only [mem_insert, mem_singleton] at hj
        rcases hj with rfl | rfl <;> omega
      exact le_trans (le_trans hmax_le hmaxY) (le_of_lt ht_hi)
  -- Step 5: Contradiction via finiteness of level H₂.
  set H₂ := maxA N₂
  have htrap : ∀ k, maxA (N₂ + k) ≤ H₂ := by
    intro k
    induction k with
    | zero => simp [H₂]
    | succ k ih =>
      exact le_trans (by simpa [Nat.add_assoc] using hdecr (N₂ + k) (by omega)) ih
  have hinf : (Set.range (fun k => a (N₂ + k))).Infinite :=
    Set.infinite_range_of_injective (hinj.comp (fun _ _ h => by omega))
  have hsub : Set.range (fun k => a (N₂ + k)) ⊆
      {A : Finset ℕ | ∃ hA : A ∈ F.W, A.max' (F.nonempty_of_mem hA) ≤ H₂} := by
    rintro _ ⟨k, rfl⟩
    exact ⟨hmem (N₂ + k), htrap k⟩
  exact hinf ((F.finite_max_le H₂).subset hsub)

/-! ## Section 5: Theorem 3 — Explicit Effective Upper Bound on `a⁻¹(M)` -/

/-- Number of valid Zeckendorf subsets of `{0, ..., k - 1}` is at most `F_{k+2}`. -/
lemma card_zeck_subset_range_le (k : ℕ) :
    ((Finset.range k).powerset.filter IsZeck).card ≤ Nat.fib (k + 2) := by
  have hcard :
      (((Finset.range k).powerset.filter IsZeck).image zeckVal).card ≤
        (Finset.range (Nat.fib (k + 2))).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨S, hS, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hS
    rw [Finset.mem_range]
    exact zeckVal_lt_fib_of_lt hS.2 (fun j hj => Finset.mem_range.mp (hS.1 hj))
  have hinj : Set.InjOn zeckVal ↑((Finset.range k).powerset.filter IsZeck) := by
    intro S₁ h₁ S₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
    exact zeckVal_injective h₁.2 h₂.2 heq
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  exact hcard

lemma fib_add_four_le_three_mul (k : ℕ) : Nat.fib (k + 4) ≤ 3 * Nat.fib (k + 2) := by
  have h1 : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 2)
  have h2 : Nat.fib (k + 3) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
    simpa [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
  have h3 : Nat.fib (k + 1) ≤ Nat.fib (k + 2) := Nat.fib_mono (by omega)
  omega

/-- **Theorem 3 (Effective Appearance Bound):** For every `M > 0`, `M` appears in A370630
at some 0-based index `n < F_{maxBit M + 2M + 3 + 3M · 2^M}` (i.e., 1-based position
`a⁻¹(M) ≤ F_{maxBit M + 2M + 3 + 3M · 2^M}`). -/
theorem a370630_effective_bound (M : ℕ) (hM : 0 < M) :
    ∃ n < Nat.fib (maxBit M + 2 * M + 3 + 3 * M * 2 ^ M),
      seqFrom 1 one_pos n = M := by
  set f := seqFrom 1 one_pos
  have hfinj : Function.Injective f := seqFrom_injective 1 one_pos
  set S := zeck M
  have hS_ne : S.Nonempty := zeck_nonempty hM
  set s_max := maxBit M
  set N := Nat.fib (s_max + 2 * M + 3 + 3 * M * 2 ^ M)
  by_contra hmiss
  push Not at hmiss
  let isTaintIdx : ℕ → Prop := fun m =>
    ∃ u ∈ S, ∃ t ≥ s_max + 2, f m = Nat.fib (t + 2) + Nat.fib (u + 2)
  classical
  set Tidx := (Finset.range (N - 1)).filter isTaintIdx
  set U := Tidx.image (fun m => maxBit (f m))
  have hU_mem_iff : ∀ t : ℕ, t ∈ U ↔
      ∃ m < N - 1, ∃ u ∈ S, t ≥ s_max + 2 ∧ f m = Nat.fib (t + 2) + Nat.fib (u + 2) := by
    intro t
    simp only [U, Tidx, Finset.mem_image, Finset.mem_filter, Finset.mem_range, isTaintIdx]
    constructor
    · rintro ⟨m, ⟨hm, u, hu, t', ht', heq⟩, hmb⟩
      have hu_le : u ≤ s_max := le_maxBit hu
      have hut' : u + 2 ≤ t' := by omega
      have hmb_eq : maxBit (f m) = t' := by
        rw [heq]
        have hpos : 0 < Nat.fib (t' + 2) + Nat.fib (u + 2) := by
          have := fib_add_two_pos t'; omega
        exact (maxBit_eq_iff hpos).mpr ⟨Nat.le_add_right _ _, fib_pair_lt hut'⟩
      rw [hmb_eq] at hmb
      subst hmb
      exact ⟨m, hm, u, hu, ht', heq⟩
    · rintro ⟨m, hm, u, hu, ht, heq⟩
      have hu_le : u ≤ s_max := le_maxBit hu
      have hut : u + 2 ≤ t := by omega
      have hmb_eq : maxBit (f m) = t := by
        rw [heq]
        have hpos : 0 < Nat.fib (t + 2) + Nat.fib (u + 2) := by
          have := fib_add_two_pos t; omega
        exact (maxBit_eq_iff hpos).mpr ⟨Nat.le_add_right _ _, fib_pair_lt hut⟩
      exact ⟨m, ⟨hm, u, hu, t, ht, heq⟩, hmb_eq⟩
  -- Step 1: |U| ≤ M - 1.
  have hU_card : U.card ≤ M - 1 := by
    have h1 : U.card ≤ Tidx.card := Finset.card_image_le
    have h2 : Tidx.card ≤ (Finset.Ico 1 M).card := by
      have himg : (Tidx.image (fun m => f (m + 1))).card ≤ (Finset.Ico 1 M).card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨m, hm, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range] at hm
        rcases hm with ⟨hm_lt, u, hu, t, ht, heq⟩
        have hu_le : u ≤ s_max := le_maxBit hu
        have hut : u + 2 ≤ t := by omega
        have ht_notS : t ∉ S := fun htS => by have := le_maxBit htS; omega
        have hcard1 : (zeck (f m) ∩ S).card = 1 := by
          rw [heq, zeck_pair hut]
          have hinter : ({u, t} : Finset ℕ) ∩ S = {u} := by
            ext i
            simp only [mem_inter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, hiS⟩
              · rfl
              · exact absurd hiS ht_notS
            · rintro rfl
              exact ⟨Or.inl rfl, hu⟩
          rw [hinter, Finset.card_singleton]
        have hleM : f (m + 1) ≤ M :=
          seqFrom_le_of_valid hM (fun i hi => hmiss i (by omega)) hcard1
        have hneM : f (m + 1) ≠ M := hmiss (m + 1) (by omega)
        rw [Finset.mem_Ico]
        exact ⟨seqFrom_pos 1 one_pos (m + 1), by omega⟩
      have hinj_s : Function.Injective (fun m => f (m + 1)) :=
        hfinj.comp Nat.succ_injective
      rw [Finset.card_image_of_injective _ hinj_s] at himg
      exact himg
    rw [Nat.card_Ico] at h2
    omega
  -- Untainted y(u, t) is unused through index N - 2.
  have huntainted : ∀ u ∈ S, ∀ t ≥ s_max + 2, t ∉ U → ∀ i < N - 1,
      f i ≠ Nat.fib (t + 2) + Nat.fib (u + 2) := by
    intro u hu t ht htU i hi heq
    exact htU ((hU_mem_iff t).mpr ⟨i, hi, u, hu, ht, heq⟩)
  -- Step 2: Necessary condition for K_{n+1} > K_n when K_n ≥ L := s_max + 2M + 1.
  set K : ℕ → ℕ := maxBitUpTo f
  set L := s_max + 2 * M + 1
  have hjump_cond : ∀ n < N - 1, L ≤ K n → K n < K (n + 1) →
      zeck (f n) ⊆ Finset.range (s_max + 2) ∪ U := by
    intro n hn hKL hinc
    -- First show Z(f n) ∩ S = ∅.
    have hdisj : Disjoint (zeck (f n)) S := by
      by_contra hnd
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨u, hu_fn, hu_S⟩ := hnd
      let pick : ℕ → ℕ := fun j =>
        if (s_max + 2 + 2 * j) ∈ zeck (f n) then s_max + 3 + 2 * j else s_max + 2 + 2 * j
      have hpick_inj : Function.Injective pick := by
        intro j₁ j₂ heq
        simp only [pick] at heq
        split_ifs at heq <;> omega
      set P := (Finset.range M).image pick
      have hP_card : P.card = M := by
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_range]
      have hP_not_sub : ¬ P ⊆ U := fun hsub => by
        have := Finset.card_le_card hsub
        omega
      rw [Finset.not_subset] at hP_not_sub
      obtain ⟨t, htP, htU⟩ := hP_not_sub
      rw [Finset.mem_image] at htP
      rcases htP with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      have ht_lo : s_max + 2 ≤ pick j := by simp only [pick]; split_ifs <;> omega
      have ht_hi : pick j ≤ L := by simp only [pick]; split_ifs <;> omega
      have ht_not : pick j ∉ zeck (f n) := by
        simp only [pick]
        split_ifs with h1
        · have heq : s_max + 2 + 2 * j + 1 = s_max + 3 + 2 * j := by omega
          rw [← heq]
          exact isZeck_zeck (f n) (s_max + 2 + 2 * j) h1
        · exact h1
      have hu_le : u ≤ s_max := le_maxBit hu_S
      have hut : u + 2 ≤ pick j := by omega
      set y := Nat.fib (pick j + 2) + Nat.fib (u + 2)
      have hy_pos : 0 < y := by have := fib_add_two_pos (pick j); omega
      have hy_unused : ∀ i ≤ n, f i ≠ y :=
        fun i hi => huntainted u hu_S (pick j) ht_lo htU i (by omega)
      have hy_adj : (zeck (f n) ∩ zeck y).card = 1 := by
        rw [zeck_pair hut]
        have hinter : zeck (f n) ∩ ({u, pick j} : Finset ℕ) = {u} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · rfl
            · exact absurd hi ht_not
          · rintro rfl
            exact ⟨hu_fn, Or.inl rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle_y : f (n + 1) ≤ y := seqFrom_le_of_valid hy_pos hy_unused hy_adj
      have hmb : maxBit (f (n + 1)) ≤ pick j :=
        maxBit_le_of_lt_fib (seqFrom_pos 1 one_pos (n + 1))
          (lt_of_le_of_lt hle_y (fib_pair_lt hut))
      have hK_eq : K (n + 1) ≤ K n := by
        unfold K maxBitUpTo
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (le_trans hmb (le_trans ht_hi hKL)) (le_refl _)
      omega
    -- Second, every t ∈ Z(f n) with t ≥ s_max + 2 must be in U.
    intro t ht
    rw [Finset.mem_union, Finset.mem_range]
    by_cases ht_lt : t < s_max + 2
    · exact Or.inl ht_lt
    · right
      by_contra htU
      obtain ⟨u, hu⟩ := hS_ne
      have hu_le : u ≤ s_max := le_maxBit hu
      have ht_ge : s_max + 2 ≤ t := by omega
      have hut : u + 2 ≤ t := by omega
      set y := Nat.fib (t + 2) + Nat.fib (u + 2)
      have hy_pos : 0 < y := by have := fib_add_two_pos t; omega
      have hy_unused : ∀ i ≤ n, f i ≠ y :=
        fun i hi => huntainted u hu t ht_ge htU i (by omega)
      have hu_not : u ∉ zeck (f n) := Finset.disjoint_right.mp hdisj hu
      have hy_adj : (zeck (f n) ∩ zeck y).card = 1 := by
        rw [zeck_pair hut]
        have hinter : zeck (f n) ∩ ({u, t} : Finset ℕ) = {t} := by
          ext i
          simp only [mem_inter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hi, rfl | rfl⟩
            · exact absurd hi hu_not
            · rfl
          · rintro rfl
            exact ⟨ht, Or.inr rfl⟩
        rw [hinter, Finset.card_singleton]
      have hle_y : f (n + 1) ≤ y := seqFrom_le_of_valid hy_pos hy_unused hy_adj
      have hmb : maxBit (f (n + 1)) ≤ t :=
        maxBit_le_of_lt_fib (seqFrom_pos 1 one_pos (n + 1))
          (lt_of_le_of_lt hle_y (fib_pair_lt hut))
      have ht_leK : t ≤ K n := le_trans (le_maxBit ht) (maxBit_le_maxBitUpTo f (le_refl n))
      have hK_eq : K (n + 1) ≤ K n := by
        unfold K maxBitUpTo
        rw [Finset.range_add_one, Finset.sup_insert]
        exact sup_le (le_trans hmb ht_leK) (le_refl _)
      omega
  -- Step 3: Count the number of jump indices J = {n < N - 1 | L ≤ K n ∧ K n < K (n + 1)}.
  set J := (Finset.range (N - 1)).filter (fun n => L ≤ K n ∧ K n < K (n + 1))
  have hJ_card : J.card ≤ 3 * M * 2 ^ (M - 1) - 1 := by
    set Low := (Finset.range (s_max + 2)).powerset.filter IsZeck
    set Hi := U.powerset
    let psi : ℕ → Finset ℕ × Finset ℕ := fun n =>
      (zeck (f n) ∩ Finset.range (s_max + 2), zeck (f n) ∩ U)
    have hpsi_inj : Set.InjOn psi ↑J := by
      intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_coe] at hn₁ hn₂
      rw [Finset.mem_filter, Finset.mem_range] at hn₁ hn₂
      have hsub₁ := hjump_cond n₁ hn₁.1 hn₁.2.1 hn₁.2.2
      have hsub₂ := hjump_cond n₂ hn₂.1 hn₂.2.1 hn₂.2.2
      have hzeq : zeck (f n₁) = zeck (f n₂) := by
        have h1 : zeck (f n₁) = (zeck (f n₁) ∩ Finset.range (s_max + 2)) ∪ (zeck (f n₁) ∩ U) := by
          rw [← Finset.inter_union_distrib_left]
          exact (Finset.inter_eq_left.mpr hsub₁).symm
        have h2 : zeck (f n₂) = (zeck (f n₂) ∩ Finset.range (s_max + 2)) ∪ (zeck (f n₂) ∩ U) := by
          rw [← Finset.inter_union_distrib_left]
          exact (Finset.inter_eq_left.mpr hsub₂).symm
        have hp1 : zeck (f n₁) ∩ Finset.range (s_max + 2) = zeck (f n₂) ∩ Finset.range (s_max + 2) :=
          congrArg Prod.fst heq
        have hp2 : zeck (f n₁) ∩ U = zeck (f n₂) ∩ U :=
          congrArg Prod.snd heq
        rw [h1, h2, hp1, hp2]
      exact hfinj (zeck_injective hzeq)
    have hpsi_mem : J.image psi ⊆ (Low ×ˢ Hi).erase (∅, ∅) := by
      intro p hp
      rw [Finset.mem_image] at hp
      rcases hp with ⟨n, hn, rfl⟩
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hsub := hjump_cond n hn.1 hn.2.1 hn.2.2
      rw [Finset.mem_erase, Finset.mem_product]
      refine ⟨?_, ?_, ?_⟩
      · intro hpair
        have h1 : zeck (f n) ∩ Finset.range (s_max + 2) = ∅ := congrArg Prod.fst hpair
        have h2 : zeck (f n) ∩ U = ∅ := congrArg Prod.snd hpair
        have hemp : zeck (f n) = ∅ := by
          have : zeck (f n) = (zeck (f n) ∩ Finset.range (s_max + 2)) ∪ (zeck (f n) ∩ U) := by
            rw [← Finset.inter_union_distrib_left]
            exact (Finset.inter_eq_left.mpr hsub).symm
          rw [this, h1, h2, Finset.union_empty]
        exact (Finset.not_nonempty_iff_eq_empty.mpr hemp) (zeck_nonempty (seqFrom_pos 1 one_pos n))
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.inter_subset_right, isZeck_subset (isZeck_zeck _) Finset.inter_subset_left⟩
      · rw [Finset.mem_powerset]
        exact Finset.inter_subset_right
    have hcard_le := Finset.card_le_card hpsi_mem
    rw [Finset.card_image_of_injOn hpsi_inj] at hcard_le
    have h00_mem : ((∅, ∅) : Finset ℕ × Finset ℕ) ∈ Low ×ˢ Hi := by
      rw [Finset.mem_product]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
        fun _ h => absurd h (notMem_empty _)⟩,
        Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
    rw [Finset.card_erase_of_mem h00_mem, Finset.card_product, Finset.card_powerset] at hcard_le
    have hLow : Low.card ≤ 3 * M := by
      calc
        Low.card ≤ Nat.fib (s_max + 2 + 2) := card_zeck_subset_range_le (s_max + 2)
        _ = Nat.fib (s_max + 4) := rfl
        _ ≤ 3 * Nat.fib (s_max + 2) := fib_add_four_le_three_mul s_max
        _ ≤ 3 * M := Nat.mul_le_mul_left 3 (fib_le_of_maxBit hM)
    have hHi : 2 ^ U.card ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by norm_num) hU_card
    have hprod : Low.card * 2 ^ U.card ≤ 3 * M * 2 ^ (M - 1) := Nat.mul_le_mul hLow hHi
    omega
  -- Step 4: Bound K (N - 1) ≤ s_max + 2M + 3M · 2^M.
  have hN_pos : 0 < N := Nat.fib_pos.mpr (by omega)
  have hK_bound : K (N - 1) ≤ s_max + 2 * M + 3 * M * 2 ^ M := by
    have hstep_ind : ∀ m ≤ N - 1,
        K m ≤ (L + 1) + 2 * ((Finset.range m).filter (fun n => L ≤ K n ∧ K n < K (n + 1))).card := by
      intro m
      induction m with
      | zero =>
        intro _
        have hK0 : K 0 = 0 := by
          unfold K maxBitUpTo
          have h1 : f 0 = 1 := rfl
          have hmb1 : maxBit 1 = 0 := (maxBit_eq_iff one_pos).mpr ⟨by decide, by decide⟩
          simp [h1, hmb1]
        omega
      | succ m ih =>
        intro hm
        have ih' := ih (by omega)
        have hstep : K (m + 1) ≤ K m + 2 := maxBitUpTo_succ_le 1 one_pos m
        by_cases hKm : L ≤ K m
        · by_cases hinc : K m < K (m + 1)
          · have hfilt :
                ((Finset.range (m + 1)).filter (fun n => L ≤ K n ∧ K n < K (n + 1))).card =
                ((Finset.range m).filter (fun n => L ≤ K n ∧ K n < K (n + 1))).card + 1 := by
              rw [Finset.range_add_one, Finset.filter_insert, if_pos ⟨hKm, hinc⟩,
                Finset.card_insert_of_notMem (by simp)]
            rw [hfilt]
            omega
          · have hle : K (m + 1) ≤ K m := Nat.not_lt.mp hinc
            have hmono_c :
                ((Finset.range m).filter (fun n => L ≤ K n ∧ K n < K (n + 1))).card ≤
                ((Finset.range (m + 1)).filter (fun n => L ≤ K n ∧ K n < K (n + 1))).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (by omega)))
            omega
        · omega
    have h1 : K (N - 1) ≤ (L + 1) + 2 * J.card := hstep_ind (N - 1) (le_refl _)
    have hpow : 2 * (3 * M * 2 ^ (M - 1)) = 3 * M * 2 ^ M := by
      have h2 : 2 * 2 ^ (M - 1) = 2 ^ M := by
        rw [mul_comm, ← pow_succ]
        congr 1
        omega
      calc
        2 * (3 * M * 2 ^ (M - 1)) = 3 * M * (2 * 2 ^ (M - 1)) := by ring
        _ = 3 * M * 2 ^ M := by rw [h2]
    have hpos_p : 1 ≤ 3 * M * 2 ^ (M - 1) := by
      have : 1 ≤ 2 ^ (M - 1) := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    omega
  -- Step 5: All f 0, ..., f (N - 1) lie in {1, ..., N - 1}, impossible by pigeonhole!
  have hlt_N : ∀ i < N, f i < N := by
    intro i hi
    have hmb : maxBit (f i) ≤ K (N - 1) := maxBit_le_maxBitUpTo f (by omega)
    calc
      f i < Nat.fib (maxBit (f i) + 3) := lt_fib_of_maxBit
      _ ≤ N := Nat.fib_mono (by omega)
  have hcard_pigeon :
      ((Finset.range N).image f).card ≤ (Finset.Ico 1 N).card := by
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico]
    exact ⟨seqFrom_pos 1 one_pos i, hlt_N i hi⟩
  rw [Finset.card_image_of_injective _ hfinj, Finset.card_range, Nat.card_Ico] at hcard_pigeon
  omega

/-! ## Section 6: Initial-Term Sanity Check (`a370630 1..3 = 1, 4, 3`) -/

private lemma zeck_1 : zeck 1 = {0} := by
  have h : zeckVal ({0} : Finset ℕ) = 1 := by decide
  rw [← h]
  exact zeck_zeckVal (by decide)

private lemma zeck_2 : zeck 2 = {1} := by
  have h : zeckVal ({1} : Finset ℕ) = 2 := by decide
  rw [← h]
  exact zeck_zeckVal (by decide)

private lemma zeck_3 : zeck 3 = {2} := by
  have h : zeckVal ({2} : Finset ℕ) = 3 := by decide
  rw [← h]
  exact zeck_zeckVal (by decide)

private lemma zeck_4 : zeck 4 = {0, 2} := by
  have h : Nat.fib (2 + 2) + Nat.fib (0 + 2) = 4 := by decide
  rw [← h]
  exact zeck_pair (u := 0) (t := 2) (by omega)

theorem a370630_1 : a370630 1 = 1 := rfl

theorem a370630_2 : a370630 2 = 4 := by
  change seqFrom 1 one_pos 1 = 4
  have hle : seqFrom 1 one_pos 1 ≤ 4 := by
    apply seqFrom_le_of_valid (by norm_num)
    · intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      change (1 : ℕ) ≠ 4
      omega
    · change (zeck 1 ∩ zeck 4).card = 1
      rw [zeck_1, zeck_4]
      decide
  have hspec := seqFrom_succ_spec 1 one_pos 0
  have hpos : 0 < seqFrom 1 one_pos 1 := hspec.1
  have hne1 : seqFrom 1 one_pos 1 ≠ 1 := by
    intro h
    exact hspec.2.1 (by simp [h, seqFrom_zero])
  have hadj : (zeck 1 ∩ zeck (seqFrom 1 one_pos 1)).card = 1 := hspec.2.2
  have hne2 : seqFrom 1 one_pos 1 ≠ 2 := by
    intro h; rw [h, zeck_1, zeck_2] at hadj; revert hadj; decide
  have hne3 : seqFrom 1 one_pos 1 ≠ 3 := by
    intro h; rw [h, zeck_1, zeck_3] at hadj; revert hadj; decide
  omega

theorem a370630_3 : a370630 3 = 3 := by
  change seqFrom 1 one_pos 2 = 3
  have ha1 : seqFrom 1 one_pos 1 = 4 := a370630_2
  have hle : seqFrom 1 one_pos 2 ≤ 3 := by
    apply seqFrom_le_of_valid (by norm_num)
    · intro i hi
      interval_cases i
      · change (1 : ℕ) ≠ 3; omega
      · rw [ha1]; omega
    · rw [ha1, zeck_4, zeck_3]
      decide
  have hspec := seqFrom_succ_spec 1 one_pos 1
  have hpos : 0 < seqFrom 1 one_pos 2 := hspec.1
  have hne1 : seqFrom 1 one_pos 2 ≠ 1 := seqFrom_ne_prev (i := 0) (n := 2) (by omega)
  have hadj : (zeck 4 ∩ zeck (seqFrom 1 one_pos 2)).card = 1 := by
    simpa [ha1] using hspec.2.2
  have hne2 : seqFrom 1 one_pos 2 ≠ 2 := by
    intro h; rw [h, zeck_4, zeck_2] at hadj; revert hadj; decide
  omega

end OeisA370630
