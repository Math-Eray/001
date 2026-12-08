import Mathlib

def mathlab_p2 (x y z : Int) : Int :=
  x * (4 * y * z - z - 1) - y * z

def mathlab_p2_a (x : Int) : Int :=
  4 * mathlab_p2 x 120 89 + 1

def mathlab_p2_factor (x : Int) : Int :=
  4 * x * 120 - x - 120

def mathlab_p2_coefficient : Int :=
  (4 * 120 - 1) * 89 - 1

theorem mathlab_main (x : Int) (hx : 1 ≤ x) :
    mathlab_p2_a x = 170520 * x - 42719 ∧
    mathlab_p2_a x % 840 = 121 ∧
    (∃ b c d : Int,
      b = 89 * mathlab_p2_factor x ∧
      c = mathlab_p2_factor x * mathlab_p2_coefficient * mathlab_p2_a x ∧
      d = 89 * mathlab_p2_factor x * mathlab_p2_coefficient ∧
      0 < b ∧ 0 < c ∧ 0 < d ∧
      4 * b * c * d = mathlab_p2_a x * (c * d + b * d + b * c)) := by
  have ha : mathlab_p2_a x = 170520 * x - 42719 := by
    unfold mathlab_p2_a mathlab_p2
    ring
  have hdecomp : 170520 * x - 42719 = 840 * (203 * x - 51) + 121 := by
    ring
  have hmod : mathlab_p2_a x % 840 = 121 := by
    rw [ha, hdecomp, Int.add_emod, Int.mul_emod] <;> norm_num
  have ha_pos : 0 < mathlab_p2_a x := by
    rw [ha]
    omega
  have hf : mathlab_p2_factor x = 479 * x - 120 := by
    unfold mathlab_p2_factor
    ring
  have hf_pos : 0 < mathlab_p2_factor x := by
    rw [hf]
    omega
  have hk_pos : 0 < mathlab_p2_coefficient := by
    norm_num [mathlab_p2_coefficient]
  have hz_pos : (0 : Int) < 89 := by norm_num
  refine ⟨ha, hmod, ?_⟩
  refine ⟨89 * mathlab_p2_factor x,
    mathlab_p2_factor x * mathlab_p2_coefficient * mathlab_p2_a x,
    89 * mathlab_p2_factor x * mathlab_p2_coefficient,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · exact mul_pos hz_pos hf_pos
  · exact mul_pos (mul_pos hf_pos hk_pos) ha_pos
  · exact mul_pos (mul_pos hz_pos hf_pos) hk_pos
  · rw [ha, hf]
    unfold mathlab_p2_coefficient
    ring
