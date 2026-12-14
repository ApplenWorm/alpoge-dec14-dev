import P.M96061

namespace w439130.w733592.w259096

open w439130.w733592

private def w472249 {k L : Type} [Field k] [Field L] [Algebra k L] (w720879 : ValuationSubring L) :
    Submodule w720879 (Ω[L⁄k] × L) where
  carrier := {x | x.1 = 0 ∧ w720879.valuation x.2 < 1}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨by simp [hx1, hy1], ?_⟩
    exact lt_of_le_of_lt (w720879.valuation.map_add _ _) (max_lt hx2 hy2)
  zero_mem' := by simp
  smul_mem' := by
    rintro c x ⟨hx1, hx2⟩
    refine ⟨by simp [hx1], ?_⟩
    change w720879.valuation ((c : L) * x.2) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w720879.valuation_le_one c)) hx2

section

variable {k L : Type} [Field k] [Field L] [Algebra k L]

private theorem w097757 (w720879 : ValuationSubring L) (l : L → ℚ) (hk : ∀ a : k, algebraMap k L a ∈ w720879)
    (hl : w030926 w720879 l) :
    w756942 k w720879 l ((⊥ : IntermediateField k L) : Set L) ≤ w472249 (k := k) w720879 := by
  refine Submodule.span_le.2 (Set.union_subset ?_ ?_)
  · rintro _ ⟨y, ⟨hy, hy0⟩, rfl⟩
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.1 hy
    have ha : a ≠ 0 := fun h => hy0 (by simp [h])
    have w573381 : w720879.valuation (algebraMap k L a) = 1 := by
      have h1 := (w720879.valuation_le_one_iff _).2 (hk a)
      have h2 := (w720879.valuation_le_one_iff _).2 (hk a⁻¹)
      rw [map_inv₀, map_inv₀] at h2
      have h0 : w720879.valuation (algebraMap k L a) ≠ 0 := (Valuation.ne_zero_iff _).2 (by simpa using ha)
      exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)
    refine ⟨?_, ?_⟩
    · simp [w628129]
    · simp [hl.2 _ w573381]
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨rfl, hc⟩

private theorem w141238 (w720879 : ValuationSubring L) (l : L → ℚ) {Y Y' : Set L} (hY : Y ⊆ Y') :
    w756942 k w720879 l Y ≤ w756942 k w720879 l Y' :=
  Submodule.span_mono (Set.union_subset_union_left _ (Set.image_mono (Set.sdiff_subset_sdiff_left hY)))

end

theorem w070258 (hR : w111525) {k L : Type} [Field k] [CharZero k] [Field L] [IsAlgClosed L]
    [Algebra k L] (w720879 : ValuationSubring L) (l : L → ℚ) (hk : ∀ a : k, algebraMap k L a ∈ w720879) (hl : w030926 w720879 l)
    {ι : Type} [Fintype ι] (z : ι → L) (hz : ∀ i, z i ≠ 0) (c : ι → L) (hc : ∀ i, c i ∈ w720879)
    (h : ∑ i, c i • w628129 k (z i) = 0) : w720879.valuation (∑ i, c i * (l (z i) : L)) < 1 := by
  classical
  obtain ⟨r, hr1, w367731⟩ := hR k L w720879 l ⊥ (Finset.univ.image z) hk hl
  have hsum : ((0 : Ω[L⁄k]), ∑ i, c i * (l (z i) : L)) = ∑ i, c i • (w628129 k (z i), (l (z i) : L)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, h]
  have hfix : r (0, ∑ i, c i * (l (z i) : L)) = (0, ∑ i, c i * (l (z i) : L)) := by
    simpa using hr1 1 (IntermediateField.one_mem ⊥) (∑ i, c i * (l (z i) : L))
  have hmem : r (0, ∑ i, c i * (l (z i) : L)) ∈ w756942 k w720879 l ((⊥ : IntermediateField k L) : Set L) := by
    rw [hsum, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ (⟨c i, hc i⟩ : w720879)
      (w367731 (z i) (by simp) (hz i))
  rw [hfix] at hmem
  exact (w097757 w720879 l hk hl hmem).2

theorem w694260 {k L : Type} [Field k] [Field L] [Algebra k L] (w720879 : ValuationSubring L)
    (l : L → ℚ) (E : Set L) (S : Finset (Ω[L⁄k] × L)) (hS : ∀ x ∈ S, x ∈ w756942 k w720879 l E) :
    ∃ Y : Finset L, (↑Y ⊆ E \ {0}) ∧ ∀ x ∈ S, x ∈ w756942 k w720879 l ↑Y := by
  classical
  have one : ∀ x ∈ w756942 k w720879 l E, ∃ Y : Finset L, (↑Y ⊆ E \ {0}) ∧ x ∈ w756942 k w720879 l ↑Y := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨y, hy, rfl⟩ | ⟨c, hc, rfl⟩
      · refine ⟨{y}, by simpa using hy, Submodule.subset_span (Or.inl ⟨y, ⟨by simp, hy.2⟩, rfl⟩)⟩
      · exact ⟨∅, by simp, Submodule.subset_span (Or.inr ⟨c, hc, rfl⟩)⟩
    | zero => exact ⟨∅, by simp, Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨Y₁, h₁, m₁⟩ := hx
      obtain ⟨Y₂, h₂, m₂⟩ := hy
      refine ⟨Y₁ ∪ Y₂, by simpa using Set.union_subset h₁ h₂, Submodule.add_mem _ ?_ ?_⟩
      · exact w141238 w720879 l (by simp) m₁
      · exact w141238 w720879 l (by simp) m₂
    | smul a x _ hx =>
      obtain ⟨Y, h, m⟩ := hx
      exact ⟨Y, h, Submodule.smul_mem _ a m⟩
  choose! Y hY hm using one
  refine ⟨S.biUnion fun x => Y x, ?_, fun x hx => w141238 w720879 l ?_ (hm x (hS x hx))⟩
  · simpa using fun x hx => hY x (hS x hx)
  · exact_mod_cast Finset.subset_biUnion_of_mem (fun x => Y x) hx

end w439130.w733592.w259096
