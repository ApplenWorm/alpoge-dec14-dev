import P.M27055
import P.M57109

namespace w439130.w906888
open scoped InnerProductSpace
open InnerProductSpace Submodule

theorem w369410 : w754660 := by
  intro E _ _ d b ρ hb w881811 hρ i
  have hi : (i : ℕ) < d := i.isLt
  obtain ⟨j, hj⟩ : ∃ j : Fin d, (j : ℕ) = d - 1 := ⟨⟨d - 1, by omega⟩, rfl⟩
  have hij : i ≤ j := by rw [Fin.le_def]; omega
  have hm : (j : ℕ) - i + 1 = d - i := by omega
  have w581741 : Finset.Icc i j = Finset.Ici i := by
    ext k
    have := k.isLt
    simp only [Finset.mem_Icc, Finset.mem_Ici, Fin.le_def]
    omega
  have w340144 := w140049 b hb w881811 i j hij
  rw [hm, w581741] at w340144
  obtain ⟨y, w013518, hy0, w177637, w593853⟩ := w769819 b hb i
  set m := d - (i : ℕ)
  set A := ‖gramSchmidt ℝ b i‖
  set P := ∏ k ∈ Finset.Ici i, ‖gramSchmidt ℝ b k‖
  have w155656 : 0 < m := by omega
  have hA : 0 ≤ A := norm_nonneg _
  have hY : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : (‖y‖ * A) ^ m ≤ (m : ℝ) ^ m := by
    calc (‖y‖ * A) ^ m = ‖y‖ ^ m * A ^ m := mul_pow _ _ _
      _ ≤ ‖y‖ ^ m * (√(m : ℝ) ^ m * P) := by gcongr
      _ = √(m : ℝ) ^ m * (‖y‖ ^ m * P) := by ring
      _ ≤ √(m : ℝ) ^ m * √(m : ℝ) ^ m := by gcongr
      _ = (m : ℝ) ^ m := by rw [← mul_pow, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hyA : ‖y‖ * A ≤ m :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) w155656.ne').mp key
  have h1 := hρ y w013518 hy0 w177637
  have w083854 : 0 < ρ := by
    by_contra h
    have := not_lt.mp h
    nlinarith
  have w424745 : (m : ℝ) ≤ d := by exact_mod_cast Nat.sub_le d i
  calc A ≤ A * (ρ * ‖y‖) := le_mul_of_one_le_right hA h1
    _ = ρ * (‖y‖ * A) := by ring
    _ ≤ ρ * m := by gcongr
    _ ≤ d * ρ := by nlinarith

end w439130.w906888
