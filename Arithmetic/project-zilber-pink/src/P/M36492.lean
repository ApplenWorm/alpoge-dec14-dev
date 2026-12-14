import P.M31693
import P.M82013
set_option autoImplicit false
namespace w399838.v999912.w355550

theorem w628094 : w394847 := fun _ L f B hf hb => w866936 L f B hf hb

theorem v122109 : w018890 := fun n K => by
  obtain ⟨m0, m1, w066881, w894543, w258653⟩ := w006725 n K
  obtain ⟨p, h1, h2, h3⟩ := w429480 n K (v558972 m0) m1 w066881 w894543 w258653
  refine ⟨p, h1, h2, fun g B hd h0 hb z hz hr => ?_⟩
  have hB : 0 ≤ B := by simpa using (norm_nonneg _).trans (hb 0 (by simp) (by simp; positivity))
  have hq : ((((n + K + 9) ^ 2) ^ (n + K + 9) ^ 2 : ℕ) : ℝ) ^ 13 ≤ (w731930 3 (n + K + 9) : ℕ) := by
    rw [← Nat.cast_pow, Nat.cast_le]; exact v952775 (by omega)
  obtain ⟨h4, h5⟩ := h3 g B hd.differentiableOn h0 hb z hz hr
  exact ⟨h4.trans (mul_le_mul_of_nonneg_right hq hB),
    h5.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hB) (Real.exp_pos _).le)⟩

end w399838.v999912.w355550
