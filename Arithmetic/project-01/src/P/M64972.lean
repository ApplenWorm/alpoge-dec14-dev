module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497.w886946
open w439130.w611278.w681870 w439130.w611278.Dual w439130.w611278.w561494 NumberField Polynomial IntermediateField
open scoped NNReal ENNReal
variable [Algebra w687479 ℂ]

omit [Algebra w687479 ℂ] in
theorem w744240 {L F : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ] {ι : Type}
    (x : ι → F) (χ : F →ₐ[L] ℂ) (M : IntermediateField L ℂ) (hM : ∀ i, χ (x i) ∈ M) {y : F}
    (hy : IsAlgebraic (adjoin L (Set.range x)) y) : IsAlgebraic M (χ y) := by
  have hle : (adjoin L (Set.range x)).map χ ≤ M := by
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact hM i
  let f : adjoin L (Set.range x) →+* M :=
    (χ.toRingHom.comp (algebraMap (adjoin L (Set.range x)) F)).codRestrict M
      fun e => hle ((map_mem_map _ χ).mpr e.2)
  exact hy.ringHom_of_comp_eq f χ f.injective (by ext e; rfl)

theorem w353537 {K : w186652} {F : Type} [Field F] [Algebra K F] {g : ℕ} {x : Fin g → F} (hx : v359387 K x)
    (χ : F →+* ℂ) (hχ : χ.comp (algebraMap K F) = v929462 K) :
    AlgebraicIndependent w687479 (χ ∘ x) ∧ ∀ y, w779523 (χ ∘ x) (χ y) := by
  let w570649 : F →ₐ[K] ℂ := { χ with commutes' := fun k => RingHom.congr_fun hχ k }
  refine ⟨(hx.1.map' (f := w570649) χ.injective).extendScalars w687479, fun y => ?_⟩
  have := hx.2
  exact w744240 x w570649 ((adjoin w687479 (Set.range (χ ∘ x))).restrictScalars K)
    (fun i => subset_adjoin w687479 _ (Set.mem_range_self i)) (Algebra.IsAlgebraic.isAlgebraic y)

theorem w568240 {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} {T : Fin g → F} (hT : v359387 w687479 T)
    (a : F →ₐ[w687479] ℂ) (y : F) : w779523 (a ∘ T) (a y) := by
  have := hT.2
  exact w744240 T a _ (fun i => subset_adjoin w687479 _ (Set.mem_range_self i))
    (Algebra.IsAlgebraic.isAlgebraic y)

end w439130.w611278.v274497.w886946
