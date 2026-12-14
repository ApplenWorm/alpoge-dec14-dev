import Mathlib
import P.M81238

set_option autoImplicit false
noncomputable section
namespace w581521.E7
open Polynomial NumberField

def w104918 (P : ℚ[X]) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (P.rootSet ℂ)

instance w277116 (P : ℚ[X]) : IsSplittingField ℚ (w104918 P) P :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)

instance w891061 (P : ℚ[X]) : FiniteDimensional ℚ (w104918 P) :=
  IsSplittingField.finiteDimensional _ P

instance w289695 (P : ℚ[X]) : Normal ℚ (w104918 P) := Normal.of_isSplittingField P

instance w024732 (P : ℚ[X]) : IsGalois ℚ (w104918 P) :=
  isGalois_iff.2 ⟨inferInstance, inferInstance⟩

instance w505589 (P : ℚ[X]) : NumberField (w104918 P) := {}

theorem w461449 (L : E.w870640) [FiniteDimensional ℚ L] :
    ∃ P : ℚ[X], L ≤ w104918 P := by
  let b := Module.finBasis ℚ L
  have hint : ∀ i, IsIntegral ℚ ((b i : L) : ℂ) := fun i =>
    ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map (IsScalarTower.toAlgHom ℚ L ℂ))
  let P : ℚ[X] := ∏ i, minpoly ℚ ((b i : L) : ℂ)
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => minpoly.ne_zero (hint i)
  refine ⟨P, ?_⟩
  have hb : ∀ i, ((b i : L) : ℂ) ∈ w104918 P := by
    intro i
    refine IntermediateField.subset_adjoin ℚ _ (Polynomial.mem_rootSet.2 ⟨hP0, ?_⟩)
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (minpoly.aeval ℚ _)
  intro a ha
  have h1 := congrArg (fun y : L => (y : ℂ)) (b.sum_repr ⟨a, ha⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at h1
  rw [← h1]
  exact IntermediateField.sum_mem _ fun i _ => IntermediateField.smul_mem _ (hb i)

theorem w447827 : w874285 := by
  intro w618489 w662960 L σ r hfd hr
  obtain ⟨c, hc⟩ := w618489
  obtain ⟨P, hle⟩ := w461449 L
  set L' := w104918 P
  let σ' : L' ≃ₐ[ℚ] L' :=
    (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)).restrictNormal L'
  have hσ' : ∀ a : L', ((σ' a : L') : ℂ) = σ a := fun a =>
    AlgEquiv.restrictNormal_commutes (AlgEquiv.ofRingEquiv (f := σ) (fun q => map_ratCast σ q)) L' a
  set rr := r * (discr L').natAbs
  have w227885 : 0 < rr := Nat.mul_pos hr (Int.natAbs_pos.2 (discr_ne_zero L'))
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, w613992, -⟩ := hc ℚ L' σ' rr w227885
  have hdisc : ¬ (p : ℤ) ∣ discr L' := by
    intro h
    apply hpr
    have h2 := Int.natAbs_dvd_natAbs.2 h
    rw [Int.natAbs_natCast] at h2
    exact Dvd.dvd.mul_left h2 r
  obtain ⟨v, w573381, w333519, -⟩ := w662960 ℚ L' (algebraMap L' ℂ) σ' p Q hp hdisc hQ hnorm w613992
  refine ⟨p, v, w573381, fun h => hpr (Dvd.dvd.mul_right h _), fun a ha => ?_⟩
  have h1 := w333519 ⟨a, hle ha⟩
  rw [IntermediateField.algebraMap_apply] at h1
  rw [h1, IntermediateField.algebraMap_apply, hσ']

end w581521.E7
