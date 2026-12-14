module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

open Module Matrix

namespace w608646

theorem w325026 {ι X : Type} [Fintype ι] (F : ι → X → ℂ) :
    ∃ s : Finset ι, LinearIndepOn ℂ F (s : Set ι) ∧
      ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι)) := by
  classical
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun t : Finset ι => LinearIndepOn ℂ F (t : Set ι)) Finset.card
    ⟨∅, by simp⟩
  rw [Finset.mem_filter] at hs
  refine ⟨s, hs.2, fun i => ?_⟩
  by_cases hi : i ∈ s
  · exact Submodule.subset_span ⟨i, hi, rfl⟩
  · by_contra w217862
    have w627888 : LinearIndepOn ℂ F ((insert i s : Finset ι) : Set ι) := by
      rw [Finset.coe_insert, linearIndepOn_insert (by simpa using hi)]
      exact ⟨hs.2, w217862⟩
    have hle := hmax (insert i s) (by simpa using w627888)
    rw [Finset.card_insert_of_notMem hi] at hle
    omega

theorem v894845 {ι X : Type} [Fintype ι] (F : ι → X → ℂ) (x : ι → X) (s : Finset ι)
    (w477261 : ∀ i, F i ∈ Submodule.span ℂ (F '' (s : Set ι))) :
    (Matrix.of fun i j => F i (x j)).rank ≤ s.card := by
  classical
  let L : (X → ℂ) →ₗ[ℂ] (ι → ℂ) := LinearMap.funLeft ℂ ℂ x
  have w908846 : ∀ i, L (F i) ∈ Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ)) := by
    intro i
    rw [Finset.coe_image, show (fun k => L (F k)) = ⇑L ∘ F from rfl, Set.image_comp,
      Submodule.span_image]
    exact Submodule.mem_map_of_mem (w477261 i)
  rw [Matrix.rank_eq_finrank_span_row]
  calc finrank ℂ (Submodule.span ℂ (Set.range (Matrix.of fun i j => F i (x j)).row))
      ≤ finrank ℂ (Submodule.span ℂ ((s.image fun k => L (F k) : Finset (ι → ℂ)) : Set (ι → ℂ))) := by
        apply Submodule.finrank_mono
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact w908846 i
    _ ≤ (s.image fun k => L (F k)).card := finrank_span_finset_le_card _
    _ ≤ s.card := Finset.card_image_le

end w608646

open w608646 in
theorem w034476 : w908739 := by
  intro hR ι X _ F x
  obtain ⟨s, hind, w477261⟩ := w325026 F
  refine ⟨s, hind, ?_⟩
  have h := hR ι (Matrix.of fun i j => F i (x j))
  have hrank : ((Matrix.of fun i j => F i (x j)).rank : ℝ) ≤ s.card := by
    exact_mod_cast v894845 F x s w477261
  have w592256 : (Matrix.of fun i j => F i (x j)).trace = ∑ i, F i (x i) := by
    simp [Matrix.trace]
  rw [w592256] at h
  simp only [Matrix.of_apply] at h
  calc ‖∑ i, F i (x i)‖ ^ 2 ≤ _ := h
    _ ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hrank (by positivity)

end w387988.w875162.w457474
