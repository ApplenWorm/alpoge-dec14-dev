module
public import P.M65650

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField

private theorem w835056 (L : Type) [Field L] [NumberField L] (c : L) :
    ∏ s : L →+* ℂ, ‖s c‖ = |(Algebra.norm ℚ c : ℝ)| := by
  classical
  have h : ‖algebraMap ℚ ℂ (Algebra.norm ℚ c)‖ = ∏ σ : L →ₐ[ℚ] ℂ, ‖σ c‖ := by
    rw [Algebra.norm_eq_prod_embeddings ℚ ℂ c, norm_prod]
  rw [Fintype.prod_equiv (RingHom.equivRatAlgHom L ℂ) (fun s => ‖s c‖)
      (fun σ => ‖σ c‖) fun _ => by simp [RingHom.equivRatAlgHom_apply], ← h,
    eq_ratCast, ← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem w424649 : w772838 := by
  intro L _ _ c hc
  rw [← w835056, Real.log_prod]
  intro s _
  rw [norm_ne_zero_iff]
  exact (map_ne_zero s).mpr hc

end w439130.w611278
