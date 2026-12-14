module
public import P.M01398

@[expose] public section

namespace w387988

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem w274808 {ι : Type} [Fintype ι] [MulAction SL(2, ℤ) ι] (f : ι → ℍ → ℂ)
    (hf : ∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) (g : SL(2, ℤ)) (τ : ℍ) :
    (open Classical in ∏ e ∈ Finset.univ.filter
        (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) (g • τ)))) =
    (open Classical in ∏ e ∈ Finset.univ.filter
        (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ))) := by
  classical
  refine Finset.prod_nbij' (fun e => MulAction.toPerm g⁻¹ * e) (fun e => MulAction.toPerm g * e)
    ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h, hh⟩ := he
    exact ⟨g⁻¹ * h, fun a => by simp [mul_smul, hh a]⟩
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h, hh⟩ := he
    exact ⟨g * h, fun a => by simp [mul_smul, hh a]⟩
  · intro e _
    ext a
    simp
  · intro e _
    ext a
    simp
  · intro e _
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, MulAction.toPerm_apply]
    rw [← hf g (g⁻¹ • e a) τ, smul_inv_smul]

end w387988
