import P.M96061

noncomputable section

namespace w439130.w733592

namespace w332717

variable {k L : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {l : L → ℚ}

theorem w141238 {A B : Set L} (h : A ⊆ B) : w756942 k O l A ≤ w756942 k O l B :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left h)))

theorem w747024 {A : Set L} {x : Ω[L⁄k] × L} (hx : x ∈ w756942 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ x ∈ w756942 k O l S := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, w333658⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact ⟨{z}, by simpa using hz, Submodule.subset_span (Or.inl ⟨z, ⟨by simp, w333658⟩, rfl⟩)⟩
    · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨S', hS', hyS⟩ := hy
    refine ⟨S ∪ S', by simpa using ⟨hS, hS'⟩, add_mem ?_ ?_⟩
    · exact w141238 (by simp) hxS
    · exact w141238 (by simp) hyS
  | smul a x _ hx =>
    obtain ⟨S, hS, hxS⟩ := hx
    exact ⟨S, hS, Submodule.smul_mem _ a hxS⟩

theorem w426090 {A : Set L} (T : Finset L) (f : L → Ω[L⁄k] × L)
    (h : ∀ z ∈ T, z ≠ 0 → f z ∈ w756942 k O l A) :
    ∃ S : Finset L, (S : Set L) ⊆ A ∧ ∀ z ∈ T, z ≠ 0 → f z ∈ w756942 k O l S := by
  classical
  have key : ∀ z ∈ T, ∃ S : Finset L, (S : Set L) ⊆ A ∧ (z ≠ 0 → f z ∈ w756942 k O l S) := by
    intro z hz
    by_cases w333658 : z = 0
    · exact ⟨∅, by simp, fun h => (h w333658).elim⟩
    · obtain ⟨S, hS, hm⟩ := w747024 (h z hz w333658)
      exact ⟨S, hS, fun _ => hm⟩
  choose! S hS hm using key
  refine ⟨T.biUnion S, ?_, fun z hz w333658 => w141238 ?_ (hm z hz w333658)⟩
  · intro x hx
    obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.1 hx
    exact hS z hz hxz
  · exact Finset.coe_subset.2 (Finset.subset_biUnion_of_mem S hz)

theorem v797687 {E T : Set L} (h0 : (0 : L) ∈ E) {r : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L}
    (hr : w427842 k O l E T r) {x : Ω[L⁄k] × L} (hx : x ∈ w756942 k O l T) :
    r x ∈ w756942 k O l E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨z, ⟨hz, w333658⟩, rfl⟩ | ⟨c, hc, rfl⟩
    · exact hr.2 z hz w333658
    · have := hr.1 0 h0 c
      rw [map_zero] at this
      rw [this]
      exact Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx =>
    rw [LinearMap.map_smul_of_tower]
    exact Submodule.smul_mem _ a hx

variable [CharZero k] [IsAlgClosed L]

theorem w280271 (w208019 : w446477) (w351038 : w401509) (E : IntermediateField k L)
    (hk : ∀ a : k, algebraMap k L a ∈ O) (hl : w030926 O l) (s : Finset L) :
    ∀ T : Finset L, (∀ z ∈ T, IsAlgebraic (IntermediateField.adjoin k ((E : Set L) ∪ s)) z) →
      ∃ r, w427842 k O l E T r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro T hT
    refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz w333658 => w141238 ?_ (w208019 k L O l _ z hk hl w333658 (hT z hz))⟩
    have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(∅ : Finset L)) ≤ E :=
      IntermediateField.adjoin_le_iff.2 (by simp)
    exact fun x hx => hle hx
  | insert t s ht ih =>
    intro T hT
    set F' := IntermediateField.adjoin k ((E : Set L) ∪ s)
    let w926895 : IntermediateField k L := (algebraicClosure F' L).restrictScalars k
    have : IsAlgClosed w926895 := (algebraicClosure.isAlgClosure (F := F') (E := L)).isAlgClosed
    have w769927 : ∀ x ∈ F', x ∈ w926895 := fun x hx =>
      mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : F'))
    have w463308 : ∀ y ∈ E, y ∈ w926895 := fun y hy => w769927 y (IntermediateField.subset_adjoin k _ (Or.inl hy))
    have w647807 : ∀ y ∈ s, y ∈ w926895 := fun y hy => w769927 y (IntermediateField.subset_adjoin k _ (Or.inr hy))
    obtain ⟨r1, w735994, hr1⟩ : ∃ r1 : (Ω[L⁄k] × L) →ₗ[L] Ω[L⁄k] × L,
        (∀ y ∈ w926895, ∀ c, r1 (KaehlerDifferential.D k L y, c) = (KaehlerDifferential.D k L y, c)) ∧
          ∀ z ∈ T, z ≠ 0 → r1 (w628129 k z, (l z : L)) ∈ w756942 k O l w926895 := by
      by_cases htF : IsAlgebraic F' t
      · have w259759 : t ∈ w926895 := mem_algebraicClosure_iff.2 htF
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ w926895 := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact w463308 x hx
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact w259759
            · exact w647807 x hx
        refine ⟨LinearMap.id, fun _ _ _ => rfl, fun z hz w333658 => ?_⟩
        exact w208019 k L O l w926895 z hk hl w333658
          (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := w926895.toSubalgebra) hle (hT z hz))
      · have w592256 : Transcendental w926895 t := Transcendental.algebraicClosure htF
        let G : IntermediateField k L := (IntermediateField.adjoin w926895 {t}).restrictScalars k
        have w076892 : ∀ y ∈ w926895, y ∈ G := fun y hy =>
          IntermediateField.algebraMap_mem (IntermediateField.adjoin w926895 {t}) (⟨y, hy⟩ : w926895)
        have hle : IntermediateField.adjoin k ((E : Set L) ∪ ↑(insert t s)) ≤ G := by
          rw [IntermediateField.adjoin_le_iff]
          rintro x (hx | hx)
          · exact w076892 x (w463308 x hx)
          · rw [Finset.coe_insert] at hx
            rcases hx with rfl | hx
            · exact IntermediateField.subset_adjoin w926895 {x} (Set.mem_singleton x)
            · exact w076892 x (w647807 x hx)
        have hG : ∀ z ∈ T, z ≠ 0 → (w628129 k z, (l z : L)) ∈ w756942 k O l G := fun z hz w333658 =>
          w208019 k L O l G z hk hl w333658
            (IsAlgebraic.tower_top_of_subalgebra_le (R := k) (S := L) (B := G.toSubalgebra) hle (hT z hz))
        obtain ⟨S, w903318, hS⟩ := w426090 T (fun z => (w628129 k z, (l z : L))) hG
        obtain ⟨r1, w735994, hr1⟩ := w351038 k L O l w926895 t S hk hl w592256 fun z hz => w903318 hz
        exact ⟨r1, w735994, fun z hz w333658 => v797687 (zero_mem w926895) ⟨w735994, hr1⟩ (hS z hz w333658)⟩
    obtain ⟨S, w215397, hS⟩ := w426090 T (fun z => r1 (w628129 k z, (l z : L))) hr1
    obtain ⟨r2, w568457, w367731⟩ := ih S fun z hz => mem_algebraicClosure_iff.1 (w215397 hz)
    refine ⟨r2 ∘ₗ r1, fun y hy c => ?_, fun z hz w333658 => v797687 (zero_mem E) ⟨w568457, w367731⟩ (hS z hz w333658)⟩
    rw [LinearMap.comp_apply, w735994 y (w463308 y hy), w568457 y hy]

end w332717

open w332717 in
theorem w930572 : w047818 := by
  intro w208019 w351038 k L _ _ _ _ _ O l E T hk hl
  exact w280271 w208019 w351038 E hk hl T T fun z hz =>
    isAlgebraic_algebraMap (⟨z, IntermediateField.subset_adjoin k _ (Or.inr hz)⟩ :
      IntermediateField.adjoin k ((E : Set L) ∪ T))

end w439130.w733592
