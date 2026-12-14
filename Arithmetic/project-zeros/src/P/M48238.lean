module
public import P.M91504
public import P.M28371

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w200861
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w254404 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r e : ℕ) (s₀ s₁ : w354910 L) (b : ι → w354910 L)
      (X : w131897 → w778835 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : w131897 → w778835 E.w.D (E.P ^ e))
      (H H' : w131897 → w778835 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → w131897 → w778835 E.w.D (E.P ^ e)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → r ≤ e → (∀ τ j μ, s₀ τ j μ ≤ s₁ τ j μ) →
      E.w323743 m s₀ (E.P ^ e) → E.w323743 m s₀ (E.P ^ e * E.Υ ^ 2) → E.w323743 m s₁ (E.P ^ e * E.Υ ^ 2) →
      E.w323743 m s₁ (E.P ^ e * E.Υ ^ 4) → (∀ z, E.w323743 m (b z) (E.P ^ e)) →
      E.w328791 m r (E.Z ^ k')⁻¹ s₀ → E.w328791 m r (E.Z ^ k')⁻¹ s₁ → (∀ z, E.w328791 m r (E.Z ^ k')⁻¹ (b z)) →
      E.v886155 m r (E.P ^ e) → E.v886155 m r (E.P ^ e * E.Υ ^ 4) →
      w369767 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω)) →
      dist (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ (E.w947723 (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.w947723 X Y)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T))
          (E.S.v040221 (E.ℛ.w293067 s₁ _ (E.w947723 X Y) ⊞₂ E.ℛ.w293067 s₀ _ (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) ⊞₂ E.w158919 b (fun _ => E.P ^ e) T)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₀, h₀⟩ := w837589.w880173 (L := L) k
  obtain ⟨c₁, h₁⟩ := w837589.w919029 (L := L)
  refine ⟨0, max (max c₀ c₁) 1, ?_⟩
  intro E hE ι _ _ m r e s₀ s₁ b X Y H H' T hι hr w795422 hs w029106 w260546 hf1 w092974 hfb w221876 hR1 hRb hS hS' hU
  have hVU := w837589.w623712 E r e w795422 X Y H H' T hU
  have hW := w837589.w655749 E r e w795422 X Y H H' T hU
  have w873329 := h₁ E (hE.mono (by omega)) e (E.w302592 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4))
    (E.w947723 X Y) hW
  have hc : 1 ≤ E.w229224 := le_trans (by omega) hE.1
  have w800729 := w920300.v476373.w688120 E.ℛ (a := s₀) (a' := s₁) hc
    ⟨w029106.1, w029106.2.1, E.g, E.w654594, E.w989337, w029106.2.2.2.1⟩ ⟨hf1.1, hf1.2.1, E.g, E.w654594, E.w989337, hf1.2.2.2.1⟩
    hs w092974.2.2.2.2 hf1.2.2.2.2 w092974.2.2.2.2 hVU hW (-1) (Or.inr rfl) w873329
  have he := h₀ E (hE.mono (by omega))
  refine (w920300.w379801.w704844.w167573 E.S _ _).trans ?_
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero, w661912 (E.ℛ.w293067 s₁ _ _), w661912 (E.ℛ.w293067 s₁ _ _), dist_comm]
  exact w800729.trans he

end w920300.w541013.w200861

end
