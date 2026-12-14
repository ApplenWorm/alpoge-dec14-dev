import P.M86133

noncomputable section

namespace w439130.w893729.v234420

open w902588 IntermediateField

namespace w051000

theorem w950172 (k₀ F₀ : Type) [Field k₀] [Field F₀] [Algebra k₀ F₀]
    [w030724 k₀ F₀] : ∃ z : Finset F₀, adjoin k₀ (z : Set F₀) = ⊤ := by
  classical
  obtain ⟨x, -, hfin⟩ := w030724.w059386 (k := k₀) (F := F₀)
  have : IsNoetherian (adjoin k₀ {x}) F₀ := IsNoetherian.iff_fg.mpr hfin
  obtain ⟨t, ht⟩ := (⊤ : IntermediateField (adjoin k₀ {x}) F₀).fg_of_noetherian
  refine ⟨insert x t, ?_⟩
  rw [Finset.coe_insert, Set.insert_eq, ← adjoin_adjoin_left, ht, restrictScalars_top]

theorem w652438 {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) {z : Set F₀}
    (hz : adjoin k₀ z = ⊤) (y : F₀) : Φ y ∈ adjoin k (Φ '' z) := by
  have hy : y ∈ adjoin k₀ z := hz ▸ mem_top
  induction hy using adjoin_induction with
  | mem x hx => exact subset_adjoin _ _ (Set.mem_image_of_mem _ hx)
  | algebraMap x => rw [hc]; exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem w370650 {k₀ F₀ k F : Type} [Field k₀] [Field F₀] [Algebra k₀ F₀] [Field k] [Field F]
    [Algebra k F] (φ : k₀ →+* k) (Φ : F₀ →+* F)
    (hc : ∀ c, Φ (algebraMap k₀ F₀ c) = algebraMap k F (φ c)) (z : Finset F₀)
    (hz : adjoin k (Φ '' (z : Set F₀)) = ⊤) :
    w977758 (pure () : Ultrafilter Unit) (F := fun _ => F) (fun _ => φ) fun _ => Φ where
  const := w722995.w125895 _ fun _ => φ
  hom := w722995.w125895 _ fun _ => Φ
  comm c := .of_forall fun _ => hc c
  gen := ⟨z, .of_forall fun _ => hz⟩

end w051000

theorem w248724 : w623913 := by
  intro hL k₀ F₀ _ _ _ _
  obtain ⟨z, hz⟩ := w051000.w950172 k₀ F₀
  refine ⟨fun k _ _ i => ?_, fun i j hj => ?_⟩
  · let _ : Algebra k₀ k := i.toAlgebra
    obtain ⟨F, _, _, _, _, _, _, hF, htop, -⟩ := hL.w521761 k₀ F₀ k
    have hc : ∀ c, algebraMap F₀ F (algebraMap k₀ F₀ c) = algebraMap k F (i c) := fun c => by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k₀ k F]
      rfl
    refine ⟨F, _, _, hF, algebraMap F₀ F, w051000.w370650 i _ hc z ?_⟩
    rw [eq_top_iff, ← htop, adjoin_le_iff]
    rintro _ ⟨y, rfl⟩
    exact w051000.w652438 i _ hc hz y
  · refine w051000.w370650 i j.toRingHom hj z ?_
    rw [eq_top_iff]
    intro y _
    obtain ⟨x, rfl⟩ := j.surjective y
    exact w051000.w652438 i j.toRingHom hj hz x

end w439130.w893729.v234420
