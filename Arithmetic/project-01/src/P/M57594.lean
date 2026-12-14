module
public import P.M33468
public import Mathlib.RingTheory.LinearDisjoint

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual
namespace w287580

open scoped TensorProduct

variable {F C : Type} [Field F] [Algebra w687479 F] [CommRing C] [Algebra w687479 C]

private theorem w403289 {A B : Subalgebra w687479 F} (H : A.LinearDisjoint B)
    (f : A →ₐ[w687479] C) (g : B →ₐ[w687479] C) :
    ∃ h : ↥(A ⊔ B) →ₐ[w687479] C, (∀ (x : F) (hx : x ∈ A) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = f ⟨x, hx⟩) ∧
      ∀ (x : F) (hx : x ∈ B) (hx' : x ∈ A ⊔ B), h ⟨x, hx'⟩ = g ⟨x, hx⟩ := by
  refine ⟨(Algebra.TensorProduct.productMap f g).comp H.mulMap.symm.toAlgHom, ?_, ?_⟩
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (⟨x, hx⟩ ⊗ₜ[w687479] 1) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp
  · intro x hx hx'
    have e : (⟨x, hx'⟩ : ↥(A ⊔ B)) = H.mulMap (1 ⊗ₜ[w687479] ⟨x, hx⟩) := by
      apply Subtype.ext; simp
    rw [AlgHom.comp_apply, e]
    simp

private theorem w838783 {K : IntermediateField w687479 F} {A : Subalgebra w687479 F}
    (hA : A ≤ K.toSubalgebra) {ι : Type*} {v : ι → F} (w573381 : LinearIndependent K v) :
    LinearIndependent A v := by
  rw [linearIndependent_iff'] at w573381 ⊢
  intro s g hg i hi
  have := w573381 s (fun j => ⟨g j, hA (g j).2⟩) (by
    rw [← hg]; refine Finset.sum_congr rfl fun j _ => ?_; rfl) i hi
  simpa using congrArg Subtype.val this

public theorem w443685 : w954320 := by
  classical
  intro J _ E _ _ F _ _ i R C _ _ hI ρ
  let B : J → Subalgebra w687479 F := fun j => (R j).map (i j)
  let e : ∀ j, R j ≃ₐ[w687479] B j := fun j =>
    Subalgebra.equivMapOfInjective (R j) (i j) (i j).toRingHom.injective
  let ψ : ∀ j, B j →ₐ[w687479] C := fun j => (ρ j).comp (e j).symm.toAlgHom
  have hψ : ∀ j (r : R j) (h : i j r ∈ B j), ψ j ⟨i j r, h⟩ = ρ j r := by
    intro j r h
    have : (⟨i j r, h⟩ : B j) = e j r := Subtype.ext rfl
    simp only [ψ, AlgHom.comp_apply, this]
    simp
  have key : ∀ S : Finset J, ∃ h : ↥(⨆ j ∈ S, B j) →ₐ[w687479] C,
      ∀ j ∈ S, ∀ (x : F) (hx : x ∈ B j) (hx' : x ∈ ⨆ j ∈ S, B j), h ⟨x, hx'⟩ = ψ j ⟨x, hx⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h0 : (⨆ j ∈ (∅ : Finset J), B j) = ⊥ := by simp
      exact ⟨(Algebra.ofId w687479 C).comp
        ((Algebra.botEquiv w687479 F).toAlgHom.comp (Subalgebra.inclusion h0.le)), by simp⟩
    | insert k S hk ih =>
      obtain ⟨h, hh⟩ := ih
      have hle : (⨆ j ∈ S, B j) ≤
          (IntermediateField.adjoin w687479 (⋃ (j' : J) (_ : j' ≠ k), Set.range (i j'))).toSubalgebra := by
        refine iSup₂_le fun j hj => ?_
        intro x hx
        obtain ⟨r, -, rfl⟩ := Subalgebra.mem_map.mp hx
        have w713276 : j ≠ k := fun h => hk (h ▸ hj)
        exact IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.mpr ⟨j, w713276, ⟨r, rfl⟩⟩)
      have w760782 : (⨆ j ∈ S, B j).LinearDisjoint (B k) := by
        let w595790 := Module.Basis.ofVectorSpace w687479 (R k)
        let b := w595790.map (e k).toLinearEquiv
        refine Subalgebra.LinearDisjoint.of_basis_right _ _ b (w838783 hle ?_)
        have w573381 : (B k).val ∘ b = i k ∘ ((R k).val ∘ w595790) := by
          funext t; simp only [Function.comp_apply, b, Module.Basis.map_apply]; rfl
        rw [w573381]
        have hy : LinearIndependent w687479 ((R k).val ∘ w595790) :=
          w595790.linearIndependent.map' (R k).val.toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
        rw [linearIndependent_iff_finset_linearIndependent]
        intro s
        have h1 := hI k s.card ((R k).val ∘ w595790 ∘ Subtype.val ∘ s.equivFin.symm)
          (hy.comp _ (Subtype.val_injective.comp s.equivFin.symm.injective))
        exact (linearIndependent_equiv s.equivFin.symm).mp h1
      obtain ⟨h2, w402470, h2B⟩ := w403289 w760782 h (ψ k)
      have heq : (⨆ j ∈ insert k S, B j) ≤ (⨆ j ∈ S, B j) ⊔ B k := by
        rw [Finset.iSup_insert]; exact le_of_eq (sup_comm _ _)
      refine ⟨h2.comp (Subalgebra.inclusion heq), ?_⟩
      intro j hj x hx hx'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact h2B x hx _
      · have hxS : x ∈ ⨆ j ∈ S, B j := (le_iSup₂ (f := fun j (_ : j ∈ S) => B j) j hj) hx
        exact (w402470 x hxS _).trans (hh j hj x hx hxS)
  obtain ⟨h, hh⟩ := key Finset.univ
  have hle : Algebra.adjoin w687479 (⋃ j, i j '' (R j : Set (E j))) ≤ ⨆ j ∈ (Finset.univ : Finset J), B j := by
    refine Algebra.adjoin_le ?_
    intro x hx
    obtain ⟨j, r, hr, rfl⟩ := Set.mem_iUnion.mp hx
    exact (le_iSup₂ (f := fun j (_ : j ∈ (Finset.univ : Finset J)) => B j) j (Finset.mem_univ j))
      (Subalgebra.mem_map.mpr ⟨r, hr, rfl⟩)
  refine ⟨h.comp (Subalgebra.inclusion hle), fun j r hr => ?_⟩
  exact (hh j (Finset.mem_univ j) (i j r) (Subalgebra.mem_map.mpr ⟨r, r.2, rfl⟩) _).trans (hψ j r _)

end w287580
end w439130.w611278.Dual
