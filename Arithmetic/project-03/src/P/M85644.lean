import P.M90124

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084

theorem w053693 : w212733 := by
  intro σ K _ S F R hR hRS w736285
  obtain ⟨G, rfl⟩ := w736285
  have hF : F ≠ 0 := left_ne_zero_of_mul hR
  have hG : G ≠ 0 := right_ne_zero_of_mul hR
  rw [MvPolynomial.mem_supported] at hRS ⊢
  intro i hi
  apply hRS
  rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hi ⊢
  rw [degreeOf_mul_eq hF hG]
  omega

end w439130.w846084
