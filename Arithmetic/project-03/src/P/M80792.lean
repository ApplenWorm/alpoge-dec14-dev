module
public import P.M07010
public import P.M88079

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w393783 (d : ℕ) : w426207 d ≤ w087953 d := by
  unfold w426207 w087953
  nlinarith

theorem w561006 : w510443 := by
  intro d F _ _ hd x
  obtain ⟨a, ha, w337904⟩ := w737791 d F hd
    (fun w => w.embedding x) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, Complex.ofReal_im])
  refine ⟨⟨a, ha⟩, fun w => ?_⟩
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have w463900 : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have := Real.log_nonneg hD
    linarith
  have hC : (w426207 d : ℝ) ≤ w087953 d := by exact_mod_cast w393783 d
  calc w (x - ((⟨a, ha⟩ : 𝓞 F) : F))
      = ‖w.embedding x - w.embedding a‖ := by
        rw [← InfinitePlace.norm_embedding_eq, map_sub]
    _ ≤ Real.exp (w426207 d * (1 + Real.log |(discr F : ℝ)|)) := w337904 w
    _ ≤ Real.exp (w730594 F d) := by
        rw [Real.exp_le_exp, w730594]
        exact mul_le_mul_of_nonneg_right hC w463900

end w439130.v447140.v804606
