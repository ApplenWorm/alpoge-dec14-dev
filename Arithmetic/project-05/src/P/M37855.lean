module
public import P.M62941

@[expose] public section

noncomputable section

namespace w387988.w206840

open Complex w533159

private def w758070 : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem w221728 {Γ : Set ℂ} (h : w750752 Γ) :
    w330820 (w758070 ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [w195465, w900622, w758070]
  · refine Or.inr ⟨w758070.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← w758070.dist_map,
      w758070.apply_symm_apply]

private theorem w678147 {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : w166672 b (w758070 '' T) (w758070 ∘ p)) : w166672 b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, w758070.dist_map] at hd⟩

private theorem w245062 {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, w573381⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := w573381 p hp
  exact ⟨r, by simp⟩

private theorem w877466 {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : w387536 g S p) :
    w209991 (w758070 '' S) ∧
      w118625 g (w758070 '' S) (w758070 ∘ p) ∧
      ¬ Collinear ℝ {(w758070 ∘ p) 0, (w758070 ∘ p) 1, (w758070 ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨w758070.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, w758070.dist_map, hd]⟩
  · have := w245062 w758070.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem w448348 : w528626 := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := w877466 h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (w678147 hN)
    · refine Or.inr ⟨_, w221728 hΓ, ⟨e, fun k ↦ he k⟩, w678147 ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, w650047⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, w650047⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := w877466 h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, w221728 hΓ, ?_⟩
      rw [← w758070.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, w650047⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, w650047⟩
    · exact Or.inr (w678147 hN)

theorem w791625 : w787996 := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := w877466 h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : w758070 '' (S \ w758070 ⁻¹' Γ) ⊆ w758070 '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, w650047⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, w650047⟩
    refine Or.inl ⟨_, w221728 hΓ, ?_, w678147 fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← w758070.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (w678147 hN)

end w387988.w206840
