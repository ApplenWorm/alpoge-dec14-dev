module
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section
namespace w439130.v875870.w677755

open Function Set

private theorem w596313 {k K ι : Type*} [Field k] [Field K]
    [Algebra k K] (y : ι → K) (i : ι) :
    AlgebraicIndependent k y ↔ AlgebraicIndepOn k y {i}ᶜ ∧
      Transcendental (Algebra.adjoin k (y '' {i}ᶜ)) (y i) := by
  have huniv : insert i ({i}ᶜ : Set ι) = univ := by
    ext j
    by_cases h : j = i <;> simp [h]
  rw [← AlgebraicIndepOn.univ, ← huniv]
  exact AlgebraicIndepOn.insert_iff (by simp)

theorem w312713 {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι] {τ : ι → K}
    (hτ : AlgebraicIndependent k τ) (i : ι) : AlgebraicIndependent k (Function.update τ i (τ i)⁻¹) := by
  rw [w596313 _ i] at hτ ⊢
  have hoff : (fun j : ({i}ᶜ : Set ι) ↦ update τ i (τ i)⁻¹ j) =
      fun j : ({i}ᶜ : Set ι) ↦ τ j :=
    funext fun j ↦ update_of_ne (Set.mem_compl_singleton_iff.mp j.2) _ _
  have w102701 : update τ i (τ i)⁻¹ '' {i}ᶜ = τ '' {i}ᶜ :=
    Set.image_congr fun j hj ↦ update_of_ne (Set.mem_compl_singleton_iff.mp hj) _ _
  refine ⟨?_, ?_⟩
  · show AlgebraicIndependent k (fun j : ({i}ᶜ : Set ι) ↦ update τ i (τ i)⁻¹ j)
    rw [hoff]
    exact hτ.1
  · rw [w102701, update_self, Transcendental, IsAlgebraic.inv_iff]
    exact hτ.2

theorem w494704 {k K ι : Type*} [Field k] [Field K] [Algebra k K] [DecidableEq ι] (τ : ι → K)
    (i : ι) : IntermediateField.adjoin k (Set.range (Function.update τ i (τ i)⁻¹)) =
      IntermediateField.adjoin k (Set.range τ) := by
  apply le_antisymm <;> rw [IntermediateField.adjoin_le_iff] <;> rintro _ ⟨j, rfl⟩
  · by_cases h : j = i
    · subst h
      rw [update_self]
      exact inv_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
    · rw [update_of_ne h]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩
  · by_cases h : j = i
    · subst h
      have hmem : (update τ j (τ j)⁻¹ j)⁻¹ ∈
          IntermediateField.adjoin k (range (update τ j (τ j)⁻¹)) :=
        inv_mem (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)
      rwa [update_self, inv_inv] at hmem
    · rw [← update_of_ne h (τ i)⁻¹ τ]
      exact IntermediateField.subset_adjoin k _ ⟨j, rfl⟩

end w439130.v875870.w677755
