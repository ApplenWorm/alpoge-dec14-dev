module
public import P.M66704

@[expose] public section

namespace w439130.v262029.w374723.Field.v386368
open w439130.V w439130.V.w618655

namespace w826082

variable {K : Type} [Field K] [CharZero K]

theorem w229057 {E : Type} [Field E] [Algebra E K] (A : IntermediateField ℚ K) (B : IntermediateField E K)
    (h : ∀ a ∈ A, a ∈ B) {x : K} (hx : IsAlgebraic A x) : IsAlgebraic B x := by
  let _ : Algebra A B := RingHom.toAlgebra
    { toFun := fun a => ⟨a, h _ a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top B

end w826082

open w826082 in
theorem w000967 : w377997 := by
  intro K _ _ γ υ τ _ _ _ c u t hind hu hc hx
  have hle : gen u ≤ gen c := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨k, rfl⟩; exact hu k)
  have hswap : AlgebraicIndependent ℚ (Sum.elim t u) := by
    have := hind.comp (Equiv.sumComm τ υ) (Equiv.injective _)
    convert this using 1
    ext (i | i) <;> rfl
  have htu : AlgebraicIndependent (gen u) t :=
    IntermediateField.algebraicIndependent_adjoin_iff.2 (AlgebraicIndependent.sumElim_iff.1 hswap).2
  let _ : Algebra (gen u) (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower (gen u) (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic (gen u) (gen c) := by
    constructor
    intro y
    have hy : (y : K) ∈ algebraicClosure (gen u) K := by
      have : gen c ≤ (algebraicClosure (gen u) K).restrictScalars ℚ := by
        refine IntermediateField.adjoin_le_iff.2 ?_
        rintro _ ⟨j, rfl⟩
        exact mem_algebraicClosure_iff.2 (hc j)
      exact this y.2
    exact (isAlgebraic_algebraMap_iff (algebraMap (gen c) K).injective).1 (mem_algebraicClosure_iff.1 hy)
  have htc : AlgebraicIndependent (gen c) t := htu.extendScalars (gen c)
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨htc, ?_⟩
  refine IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => ?_⟩
  refine w229057 (gen (Sum.elim u t)) _ ?_ (hx x)
  intro a ha
  refine (IntermediateField.adjoin_le_iff.2 ?_ : gen (Sum.elim u t) ≤
    (IntermediateField.adjoin (gen c) (Set.range t)).restrictScalars ℚ) ha
  rintro _ ⟨i | i, rfl⟩
  · exact (IntermediateField.adjoin (gen c) (Set.range t)).algebraMap_mem (⟨u i, hu i⟩ : gen c)
  · exact IntermediateField.subset_adjoin (gen c) (Set.range t) ⟨i, rfl⟩

end w439130.v262029.w374723.Field.v386368
