module
public import P.M94832

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IntermediateField
open scoped Classical

namespace w025345

variable {F : Type} [Field F] (W : WeierstrassCurve F)

noncomputable def v812463 : w387988.w316265 W → Finset (AlgebraicClosure F)
  | WeierstrassCurve.Affine.Point.zero => ∅
  | WeierstrassCurve.Affine.Point.some x y _ => {x, y}

theorem w879702 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : w387988.w316265 W) : w465311 W σ T = T ↔ ∀ a ∈ v812463 W T, σ a = a := by
  cases T with
  | zero => simp [v812463]; rfl
  | some x y h =>
    show WeierstrassCurve.Affine.Point.some (σ x) (σ y) _ = _ ↔ _
    simp only [v812463, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    constructor
    · intro hxy
      injection hxy with h1 h2
      exact ⟨h1, h2⟩
    · rintro ⟨hx, hy⟩
      simp only [hx, hy]

theorem w595603 (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (T : w387988.w316265 W) (a : AlgebraicClosure F) (ha : a ∈ v812463 W T) :
    σ a ∈ v812463 W (w465311 W σ T) := by
  cases T with
  | zero => simp [v812463] at ha
  | some x y h =>
    show σ a ∈ ({σ x, σ y} : Finset _)
    simp only [v812463, Finset.mem_insert, Finset.mem_singleton] at ha ⊢
    rcases ha with rfl | rfl <;> simp

end w025345

open w025345 in
theorem w119419 : w025345 := by
  intro hbasis F _ _ W p _ hΔ hp
  obtain ⟨e, ⟨-, he⟩, -⟩ := hbasis F W p hΔ hp
  set S : Finset (AlgebraicClosure F) := Finset.univ.biUnion (fun v => v812463 W (e v)) with w677583
  have hS : ∀ a, a ∈ S ↔ ∃ T : w387988.w316265 W, p • T = 0 ∧ a ∈ v812463 W T := by
    intro a
    simp only [w677583, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, w573381⟩
      refine ⟨e v, ?_, w573381⟩
      rw [← map_nsmul]
      convert e.map_zero
      ext i
      simp
    · rintro ⟨T, hT, ha⟩
      obtain ⟨v, rfl⟩ := he T hT
      exact ⟨v, ha⟩
  have hfin : FiniteDimensional F (adjoin F (S : Set (AlgebraicClosure F))) :=
    finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨adjoin F (S : Set (AlgebraicClosure F)), hfin, ?_, fun σ => ?_⟩
  · refine isGalois_iff.2 ⟨inferInstance, normal_iff_forall_map_le'.2 fun σ => ?_⟩
    rw [adjoin_map, adjoin_le_iff]
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT, w404379⟩ := (hS a).1 ha
    refine subset_adjoin F _ (Finset.mem_coe.2 ((hS _).2 ⟨w465311 W σ T, ?_, w595603 W σ T a w404379⟩))
    rw [← map_nsmul, hT, map_zero]
  · rw [IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hσ T hT
      rw [w879702]
      exact fun a ha => hσ a (subset_adjoin F _ (Finset.mem_coe.2 ((hS a).2 ⟨T, hT, ha⟩)))
    · intro hσ x hx
      induction hx using adjoin_induction with
      | mem x hx =>
        obtain ⟨T, hT, ha⟩ := (hS x).1 hx
        exact (w879702 W σ T).1 (hσ T hT) x ha
      | algebraMap x => exact σ.commutes x
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | inv x _ hx => rw [map_inv₀, hx]
      | mul x y _ _ hx hy => rw [map_mul, hx, hy]

end w439130.v262029.v131027
