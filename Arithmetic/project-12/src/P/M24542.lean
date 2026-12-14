module

public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial Module
open w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

namespace w256736

variable {ι K : Type} [Field K] [CharZero K]

def v243971 (w : ι → K) (l : ι) : gen w :=
  ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem w424186 (w : ι → K) : algebraMap (gen w) K ∘ v243971 w = w := rfl

theorem w908455 (w : ι → K) : gen (v243971 w) = ⊤ := by
  apply IntermediateField.map_injective (gen w).val
  rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
  rfl

theorem v685085 [Fintype ι] (w : ι → K) : (⊤ : IntermediateField ℚ (gen w)).FG := by
  classical
  refine ⟨Finset.univ.image (v243971 w), ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact w908455 w

omit [CharZero K] in
theorem w104209 {L : Type} [Field L] (f : L →+* K) (x : ι → L) (p : MvPolynomial ι ℤ) :
    f (aeval x p) = aeval (f ∘ x) p := by
  rw [MvPolynomial.map_aeval, aeval_def, coe_eval₂Hom]
  congr 1
  exact RingHom.ext_int _ _

end w256736

open w256736 in
theorem w965172 : w129259 := by
  intro hTU w703352 σ ν K _ _ _ _ _ _ ρ x' v' ht' hind
  have hzero' := ht'.1
  have hdet' := ht'.2.1
  set ι : gen x' →+* K := algebraMap (gen x') K
  have hinj : Function.Injective ι := ι.injective
  set x₀ := v243971 x'
  have hcomp : ι ∘ x₀ = x' := w424186 x'
  have w000881 : ∀ p : MvPolynomial (σ ⊕ ν) ℤ, ι (aeval x₀ p) = aeval x' p := fun p => by
    rw [w104209, hcomp]
  have w579418 : ∀ i, aeval x₀ (ρ i) = 0 := fun i => hinj (by rw [w000881, hzero', map_zero])
  have w557112 : (Matrix.of fun i j => aeval x₀ (pderiv (.inr j) (ρ i))).det ≠ 0 := by
    intro h
    apply hdet'
    have := congrArg ι h
    rw [RingHom.map_det, map_zero] at this
    rw [← this]
    congr 1
    ext i j
    simp [w000881]
  have w835209 : AlgebraicIndependent ℚ (x₀ ∘ .inl) :=
    AlgebraicIndependent.of_comp (gen x').val (by exact hind)
  obtain ⟨w107538, w197245⟩ := w703352 σ ν (gen x') ρ x₀ (w908455 x') w579418 w557112 w835209
  have w573381 : (fun s l => ι (w107538 s (x₀ l))) = v' := by
    refine hTU σ ν K ρ x' _ v' ?_ ht'
    · obtain ⟨-, -, hδ, hsum⟩ := w197245
      refine ⟨hzero', hdet', fun s t => ?_, fun s i => ?_⟩
      · have h := hδ s t
        simp only at h ⊢
        rw [h]
        split_ifs <;> simp
      · have := congrArg ι (hsum s i)
        rw [map_zero, map_sum] at this
        rw [← this]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul, w000881]
  refine ⟨gen x', inferInstance, inferInstance, ι, w107538.reindex (Fintype.equivFin σ), x₀,
    (Fintype.equivFin σ).symm, v685085 x', hcomp, fun I => ?_⟩
  rw [w693344, RingHom.map_det, w015344, ← Matrix.det_submatrix_equiv_self (Fintype.equivFin σ).symm]
  congr 1
  ext a i
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    Basis.reindex_apply, Function.comp_apply, map_div₀]
  rw [← w573381]
  rfl

end w439130.v262029.w374723.Field.v155653
