module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w886946
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra w687479 ℂ]

def w971464 {J : Type} (t : J → ℂ) : IntermediateField w687479 ℂ :=
  (algebraicClosure (adjoin w687479 (Set.range t)) ℂ).restrictScalars w687479

theorem w355113 {J : Type} {t : J → ℂ} {z : ℂ} : z ∈ w971464 t ↔ w779523 t z :=
  mem_algebraicClosure_iff

def w824179 (B : IntermediateField w687479 ℂ) {J : Type} (t : J → ℂ) : Subfield ℂ :=
  (algebraicClosure (adjoin B (Set.range t)) ℂ).toSubfield

theorem w223961 {B : IntermediateField w687479 ℂ} {J : Type} {t : J → ℂ} {z : ℂ} :
    z ∈ w824179 B t ↔ IsAlgebraic (adjoin B (Set.range t)) z :=
  mem_algebraicClosure_iff

theorem w535945 {B : IntermediateField w687479 ℂ} {J : Type} (t : J → ℂ) {z : ℂ} (hz : z ∈ B) :
    z ∈ w824179 B t :=
  w223961.mpr ((isAlgebraic_algebraMap (⟨z, hz⟩ : B)).tower_top (adjoin B (Set.range t)))

theorem w305135 (B : IntermediateField w687479 ℂ) {J : Type} {t : J → ℂ} {z : ℂ}
    (hz : w779523 t z) : z ∈ w824179 B t := by
  rw [w223961]
  have hle : (adjoin w687479 (Set.range t)).toSubfield ≤ (adjoin B (Set.range t)).toSubfield := fun x hx =>
    (adjoin_le_iff.mpr fun y hy => subset_adjoin B _ hy :
      adjoin w687479 (Set.range t) ≤ (adjoin B (Set.range t)).restrictScalars w687479) hx
  let : Algebra (adjoin w687479 (Set.range t)) (adjoin B (Set.range t)) :=
    (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (adjoin w687479 (Set.range t)) (adjoin B (Set.range t)) ℂ :=
    .of_algebraMap_eq fun _ => rfl
  exact IsAlgebraic.tower_top (adjoin B (Set.range t)) (K := adjoin w687479 (Set.range t)) hz

theorem w712734 {J : Type} [Finite J] (t : J → ℂ) : Countable (adjoin w687479 (Set.range t)) := by
  have hQ : Cardinal.mk w687479 ≤ Cardinal.aleph0 :=
    (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w687479).trans (by simp)
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  exact Cardinal.mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le w687479 (Set.range t)).trans
    (max_le (max_le hQ hs) le_rfl))

theorem w525509 (B : IntermediateField w687479 ℂ) [Countable B] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (w824179 B t) := by
  have hB : Cardinal.mk B ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs : Cardinal.mk (Set.range t) ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.finite_range t).countable.to_subtype
  have hK : Cardinal.mk (adjoin B (Set.range t)) ≤ Cardinal.aleph0 :=
    (cardinalMk_adjoin_le B (Set.range t)).trans (max_le (max_le hB hs) le_rfl)
  have : Module.IsTorsionFree (adjoin B (Set.range t)) (algebraicClosure (adjoin B (Set.range t)) ℂ) :=
    DivisionSemiring.to_moduleIsTorsionFree
  have hL := Algebra.IsAlgebraic.cardinalMk_le_max (adjoin B (Set.range t))
    (algebraicClosure (adjoin B (Set.range t)) ℂ)
  exact Cardinal.mk_le_aleph0_iff.mp (hL.trans (max_le hK le_rfl))

theorem w059969 {I J : Type} {u : I → ℂ} {t : J → ℂ} (hu : AlgebraicIndependent w687479 u)
    (B : IntermediateField w687479 ℂ) (huB : ∀ i, u i ∈ B) (ht : AlgebraicIndependent B t) :
    AlgebraicIndependent w687479 (Sum.elim u t) := by
  have hsub : Set.range u ⊆ Set.range (algebraMap B ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨u i, huB i⟩, rfl⟩
  have h := hu.sumElim_of_tower hsub ht
  convert h.comp Sum.swap Sum.swap_leftInverse.injective using 1
  ext (i | j) <;> rfl

end w439130.w611278.v274497.w886946
