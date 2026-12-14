import P.M86133

noncomputable section

namespace w439130.w893729.v234420

open Module w902588 Filter

namespace w973972

theorem w020379 {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀] [Field F₀]
    [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [w030724 k₀ F₀]
    [∀ i, w030724 k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i}
    {sp : ∀ i, w877358 k₀ F₀ → w877358 k (F i)} (L : w325526) (w217862 : w238469 U φ Φ sp)
    {Q : ∀ i, w877358 k (F i)} (hQ : v810589 U Φ Q) (P : w877358 k₀ F₀) : ∀ᶠ i in U, Q i ≠ sp i P := by
  obtain ⟨f, hf⟩ : ∃ f, f ∉ P.R := by
    by_contra h
    exact P.ne_top (eq_top_iff.mpr fun a _ => not_not.mp fun ha => h ⟨a, ha⟩)
  have hf' : ¬ P.v494659 0 f := fun h => hf ((L.w130204 k₀ F₀ P f).mpr h)
  filter_upwards [hQ f, w217862.ge P 0 f] with i h1 h2 h3
  rw [h3, L.w130204 k (F i)] at h1
  exact hf' (h2.mp h1)

end w973972

open w973972 in
theorem w198467 : w785061 := by
  intro L w418712 w914480 w178182 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ w941772 X₀ X sp hx w217862 w
  obtain ⟨hK, w626429, hg⟩ := w914480 I U k₀ F₀ k F φ Φ w941772 X₀ X sp hx w217862
  have w713276 : ∀ i, Nonempty (w877358 k (F i)) := fun i =>
    have := L.w807625 k (F i); inferInstance
  have hA : ∀ q ∈ X₀.R w 0, ∀ᶠ i in U, Φ i q ∈ (X i).R w 0 := by
    intro q hq
    have hq' : ∀ P : w877358 k₀ F₀, P.v494659 (-((w : ℤ) • X₀.K + 0) P) q :=
      (L.w335429 k₀ F₀ _ q).mp hq
    have key : ∀ Q : ∀ i, w877358 k (F i),
        ∀ᶠ i in U, (Q i).v494659 (-((w : ℤ) • (X i).K + 0) (Q i)) (Φ i q) := by
      intro Q
      rcases w217862.all Q with hQ | ⟨P, hP⟩
      ·
        have hS : ∀ᶠ i in U, ∀ P ∈ X₀.K.support, Q i ≠ sp i P :=
          (Filter.eventually_all_finset _).mpr fun P _ => w020379 L w217862 hQ P
        filter_upwards [hS, w626429, hQ q] with i h1 h2 h3
        have h0 : (X i).K (Q i) = 0 := by
          by_contra h
          obtain ⟨P, hP, hPQ⟩ := h2 (Q i) h
          exact h1 P (Finsupp.mem_support_iff.mpr hP) hPQ
        simp only [add_zero, Finsupp.smul_apply, h0, smul_zero, neg_zero]
        exact (L.w130204 k (F i) (Q i) _).mp h3
      · filter_upwards [hP, hK P, w217862.ge P (-((w : ℤ) • X₀.K + 0) P) q] with i h1 h2 h3
        rw [h1]
        simp only [add_zero, Finsupp.smul_apply] at h3 hq' ⊢
        rw [h2]
        exact h3.mpr (hq' P)
    filter_upwards [w027198 U (fun i (Q : w877358 k (F i)) =>
    Q.v494659 (-((w : ℤ) • (X i).K + 0) Q) (Φ i q)) key] with i hi
    exact (L.w335429 k (F i) _ _).mpr hi
  refine ⟨hA, fun hg2 hw r f hf => ?_⟩
  obtain ⟨hli, w477261⟩ := hf
  have hdim : ∀ (K' : Type) [Field K'] [Algebra k K'] [w030724 k K'] (Y : Frame k K'),
      w236986 k K' = w236986 k₀ F₀ → finrank k (Y.R w 0) = finrank k₀ (X₀.R w 0) := by
    intro K' _ _ _ Y w101366
    obtain ⟨-, h1, h2⟩ := w178182 k K' Y w (w101366 ▸ hg2)
    obtain ⟨-, w157495, w497773⟩ := w178182 k₀ F₀ X₀ w hg2
    rcases Nat.lt_or_ge w 2 with h | h
    · have : w = 1 := by omega
      rw [h1 this, w157495 this, w101366]
    · rw [h2 h, w497773 h, w101366]
  have hr : finrank k₀ (X₀.R w 0) = r := by
    rw [← w477261, finrank_span_eq_card hli, Fintype.card_fin]
  filter_upwards [w418712 I U k₀ F₀ k F φ Φ w941772 r f hli, hg, (Filter.eventually_all.mpr fun j =>
    hA (f j) (w477261 ▸ Submodule.subset_span ⟨j, rfl⟩))] with i h1 h2 h3
  refine ⟨h1, ?_⟩
  have := (w178182 k (F i) (X i) w (h2 ▸ hg2)).1
  apply Submodule.eq_of_le_of_finrank_eq
  · exact Submodule.span_le.mpr (Set.range_subset_iff.mpr h3)
  · rw [finrank_span_eq_card h1, Fintype.card_fin, hdim (F i) (X i) h2, hr]

end w439130.w893729.v234420
