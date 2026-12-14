module
public import P.M62425

@[expose] public section

noncomputable section

namespace w439130.w165611

open Module

namespace w708268

theorem w498234 {F : Type} [Field F] {δ : ℕ} {f : w247009 F δ} {B B' : ℕ} (h : f.w153270 B)
    (hB : B ≤ B') : f.w153270 B' :=
  le_trans h (by exact_mod_cast hB)

theorem w501910 {F : Type} [Field F] [NumberField F] (E : IntermediateField ℚ F) :
    finrank ℚ E ≤ finrank ℚ F := by
  rw [← Module.finrank_mul_finrank ℚ E F]
  exact Nat.le_mul_of_pos_right _ Module.finrank_pos

end w708268

open w708268 in
theorem w358047 : w708268 := by
  intro w272167 hMin w367026 w890316 w395855 w419171 H δ hδ d
  classical
  let w488775 : ℕ → ℕ := fun d' => Classical.choose (H δ hδ d')
  refine ⟨max (2 * δ + 2) ((Finset.range (d + 1)).sup w488775), ?_⟩
  intro F _ _ hF f
  by_cases hf : f.w153270 (2 * δ + 2)
  · exact w498234 hf (le_max_left _ _)
  have hf2 : ¬ f.w153270 2 := fun h => hf (w498234 h (by omega))
  obtain ⟨g, M, hfg, hg⟩ := hMin F δ f hf2
  rw [← w272167 F δ f g M _ hfg]
  have hg2 : ¬ g.w153270 (2 * δ + 2) := fun h => hf ((w272167 F δ f g M _ hfg).1 h)
  set E := IntermediateField.adjoin ℚ {t : F | g.w504043 ![t, 1]}
  have hsub : ∀ t : F, g.w504043 ![t, 1] → t ∈ E := fun t ht => IntermediateField.subset_adjoin ℚ _ ht
  obtain ⟨c, hc, w613851⟩ := w367026 F E.toSubfield δ g hsub hg2
  obtain ⟨h, hh⟩ := w890316 F E δ g c hc w613851
  have hnorm : h.v645707 := w419171 F δ g c h hg hc hh
  have : NumberField E := NumberField.of_intermediateField E
  have w177687 : finrank ℚ E ≤ d := hF ▸ w501910 E
  have w725415 : h.w153270 (w488775 (finrank ℚ E)) :=
    Classical.choose_spec (H δ hδ (finrank ℚ E)) E rfl h hnorm
  refine w498234 (w395855 F E δ g h c hc hh hsub _ w725415) ?_
  exact le_trans (Finset.le_sup (f := w488775) (Finset.mem_range.2 (by omega))) (le_max_right _ _)

end w439130.w165611
