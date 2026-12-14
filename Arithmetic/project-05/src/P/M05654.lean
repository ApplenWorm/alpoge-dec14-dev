import P.M42243

noncomputable section
namespace w439130.v861911.v633830
open MvPolynomial

variable {ι τ F : Type} [Field F]

private theorem w922876 (ρ : ι → MvPolynomial τ F) (i : ι) :
    w960936 ρ i = ∑ α : (ρ i).support,
      X (.inl ⟨i, α⟩) * rename Sum.inr (monomial α.1 (1 : ℤ)) := by
  simp only [w960936, rename_monomial]

private theorem w977176 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (α : (ρ i).support) :
    Sum.elim (w029893 ρ) z (.inl ⟨i, α⟩) = (ρ i).coeff α :=
  rfl

private theorem w353581 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) :
    aeval (Sum.elim (w029893 ρ) z) (w960936 ρ i) = eval z (ρ i) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [w922876, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul,
    w977176, eval_monomial]

private theorem w547313 (ρ : ι → MvPolynomial τ F) (z : τ → F) (i : ι) (t : τ) :
    aeval (Sum.elim (w029893 ρ) z) (pderiv (Sum.inr t) (w960936 ρ i)) = eval z (pderiv t (ρ i)) := by
  conv_rhs => rw [as_sum (ρ i)]
  rw [w922876, map_sum, map_sum, map_sum, map_sum, ← Finset.sum_coe_sort (ρ i).support]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Derivation.leibniz, pderiv_X_of_ne Sum.inl_ne_inr, smul_zero, add_zero, smul_eq_mul,
    pderiv_rename Sum.inr_injective, map_mul, aeval_X, aeval_rename, Sum.elim_comp_inr, pderiv_monomial,
    pderiv_monomial, aeval_monomial, w977176, eval_monomial]
  push_cast
  ring

theorem w000991 : w977180 := by
  intro ι τ F _ _ _ ρ z w i
  refine ⟨w353581 ρ z i, fun hw => ?_⟩
  rw [Fintype.sum_sum_type]
  simp only [hw, zero_mul, Finset.sum_const_zero, zero_add]
  exact Finset.sum_congr rfl fun t _ => by rw [w547313]

end w439130.v861911.v633830
