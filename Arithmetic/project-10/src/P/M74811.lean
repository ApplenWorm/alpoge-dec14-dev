module
public import P.M44687
public import Mathlib.FieldTheory.PolynomialGaloisGroup
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open Polynomial IntermediateField

theorem w258969 : w083998 := by
  intro F _ _ q hq
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  set m := minpoly ℚ α
  have hm0 : m ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral α)
  have w258830 : m.natDegree = Module.finrank ℚ F :=
    (Field.primitive_element_iff_minpoly_natDegree_eq (F := ℚ) α).1 hα
  set p := q * m with w218842
  have hp0 : p ≠ 0 := mul_ne_zero hq hm0
  have hsplit : (p.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  set R : Finset ℂ := (p.aroots ℂ).toFinset
  have w863600 : p.rootSet ℂ = (R : Set ℂ) := by rw [rootSet_def]
  have w957978 : R.card ≤ q.natDegree + Module.finrank ℚ F := by
    rw [← w258830, ← natDegree_mul hq hm0]
    exact (Multiset.toFinset_card_le _).trans
      ((card_roots' (p.map (algebraMap ℚ ℂ))).trans natDegree_map_le)
  let M : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (p.rootSet ℂ)
  haveI w045178 : IsSplittingField ℚ M p := IntermediateField.adjoin_rootSet_isSplittingField hsplit
  haveI : FiniteDimensional ℚ M := IsSplittingField.finiteDimensional M p
  haveI : Normal ℚ M := Normal.of_isSplittingField p
  haveI : IsGalois ℚ M := isGalois_iff.2 ⟨inferInstance, inferInstance⟩
  refine ⟨M, inferInstance, inferInstance, ?_, fun z hz => ?_, fun σ y => ?_⟩
  · haveI : Fact ((p.map (algebraMap ℚ ℂ)).Splits) := ⟨hsplit⟩
    calc Nat.card (M ≃ₐ[ℚ] M) = Nat.card p.Gal :=
          Nat.card_congr (AlgEquiv.autCongr (IsSplittingField.algEquiv M p)).toEquiv
      _ ≤ Nat.card (Equiv.Perm (p.rootSet ℂ)) :=
          Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective p ℂ)
      _ = (Nat.card (p.rootSet ℂ)).factorial := Nat.card_perm
      _ ≤ (q.natDegree + Module.finrank ℚ F).factorial := Nat.factorial_le (by
          rw [w863600, Nat.card_coe_set_eq, Set.ncard_coe_finset]
          exact w957978)
  · apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨hp0, by rw [w218842, map_mul, hz, zero_mul]⟩
  · have hx : y ∈ ℚ⟮α⟯ := by rw [hα]; exact IntermediateField.mem_top
    have h2 : σ y ∈ (ℚ⟮α⟯).map σ := (IntermediateField.mem_map _).2 ⟨y, hx, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    refine (IntermediateField.adjoin_simple_le_iff.2 ?_) h2
    apply IntermediateField.subset_adjoin
    rw [mem_rootSet]
    exact ⟨hp0, by
      rw [w218842, map_mul]
      exact mul_eq_zero.2 (Or.inr (by rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]))⟩

end w439130.w966260.w930355
