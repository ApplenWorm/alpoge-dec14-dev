import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

theorem w992386 : w898168 := by
  intro L σ _ _ v w573381
  have h := w573381.cardinalMk_le_trdeg
  rw [← (MvPolynomial.optionEquivLeft L σ).trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simp [Cardinal.mk_fintype] at h

end w439130.w846084
