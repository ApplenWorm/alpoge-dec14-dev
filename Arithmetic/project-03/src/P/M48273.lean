module
public import P.M37089

@[expose] public section

noncomputable section
namespace w439130.V.w121505.v468098.w232116
open Matrix Module

namespace w995011

variable {F ι β : Type} [Field F]

theorem w101943 [Fintype ι] [Fintype β] [DecidableEq β] (A : Matrix ι β F)
    (hA : A.rank = Fintype.card β) : ∃ f : β → ι, (A.submatrix f id).det ≠ 0 := by
  have htop : Submodule.span F (Set.range A.row) = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← rank_eq_finrank_span_row, hA, Module.finrank_fintype_fun_eq_card])
  obtain ⟨κ, a, -, w477261, hli⟩ := exists_linearIndependent' F A.row
  let b : Basis κ F (β → F) := Basis.mk hli (w477261.trans htop).ge
  let e : κ ≃ β := b.indexEquiv (Pi.basisFun F β)
  refine ⟨a ∘ e.symm, ?_⟩
  have w382661 : LinearIndependent F fun i => (A.submatrix (a ∘ e.symm) id) i :=
    hli.comp e.symm e.symm.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_rows_iff_isUnit.mp w382661)).ne_zero

theorem w296970 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (f : β → ι)
    (hf : (A.submatrix f id).det ≠ 0) : Function.Injective f := by
  intro j k hjk
  by_contra w713276
  exact hf (det_zero_of_row_eq w713276 (by ext l; simp [hjk]))

theorem w233860 [Fintype β] [DecidableEq β] (A : Matrix ι β F) (M : Matrix β β F) (i : ι) (j : β) :
    (A * M⁻¹) i j = (M.updateRow j (A i)).det / M.det := by
  have h1 : (A * M.adjugate) i j = (M.updateRow j (A i)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose, mulVec_transpose]
    rfl
  rw [inv_def, Ring.inverse_eq_inv', Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, h1, div_eq_inv_mul]

theorem w774339 [Fintype β] [DecidableEq β] (w : AbsoluteValue F ℝ) (A : Matrix ι β F) (f : β → ι)
    (hmax : ∀ g : β → ι, w (A.submatrix g id).det ≤ w (A.submatrix f id).det)
    (w713276 : (A.submatrix f id).det ≠ 0) (i : ι) (j : β) : w ((A * (A.submatrix f id)⁻¹) i j) ≤ 1 := by
  have w974735 : (A.submatrix f id).updateRow j (A i) = A.submatrix (Function.update f j i) id := by
    ext k l
    simp only [updateRow_apply, submatrix_apply, Function.update_apply, id_eq]
    split_ifs <;> rfl
  rw [w233860, map_div₀, w974735, div_le_one (w.pos w713276)]
  exact hmax _

end w995011

open w995011 in
theorem w228614 : w995011 := by
  intro F ι β _ _ _ _ _ w A hA
  obtain ⟨f₀, hf₀⟩ := w101943 A hA
  have : Nonempty (β → ι) := ⟨f₀⟩
  obtain ⟨f, hf⟩ := Finite.exists_max fun f : β → ι => w (A.submatrix f id).det
  have w713276 : (A.submatrix f id).det ≠ 0 := w.pos_iff.mp ((w.pos hf₀).trans_le (hf f₀))
  refine ⟨⟨f, w296970 A f w713276⟩, A * (A.submatrix f id)⁻¹, w713276, ?_,
    w774339 w A f hf w713276⟩
  change A = A * (A.submatrix f id)⁻¹ * A.submatrix f id
  rw [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr w713276), Matrix.mul_one]

end w439130.V.w121505.v468098.w232116
