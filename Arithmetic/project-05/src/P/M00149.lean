module
public import P.M20550
public import P.M79167

@[expose] public section

noncomputable section

namespace w439130.w165611.w451509

open w439130.w165611 w439130.w165611.w708268 Module

namespace w662549

theorem w414130 (B : ℕ → ℕ → ℕ) (δ d : ℕ) :
    2 * δ + 2 ≤ w962195 B δ d := by
  unfold w962195
  omega

theorem w829460 (B : ℕ → ℕ → ℕ) {δ d d' : ℕ} (hd : d' ≤ d) :
    B δ d' ≤ w962195 B δ d := by
  unfold w962195
  have : B δ d' ≤ ∑ d'' ∈ Finset.range (d + 1), B δ d'' :=
    Finset.single_le_sum (f := fun d'' => B δ d'') (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  omega

end w662549

open w662549 in
theorem w828117 : w662549 := by
  intro w272167 hMin w367026 w890316 w395855 w419171 B H δ hδ d F _ _ hF f
  classical
  by_cases hf : f.w153270 (2 * δ + 2)
  · exact w498234 hf (w414130 B δ d)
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
  have w725415 : h.w153270 (B δ (finrank ℚ E)) := H δ hδ (finrank ℚ E) E rfl h hnorm
  exact w498234 (w395855 F E δ g h c hc hh hsub _ w725415) (w829460 B w177687)

end w439130.w165611.w451509
