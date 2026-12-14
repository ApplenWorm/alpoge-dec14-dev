module
public import P.M41321
public import P.M18267
public import P.M15697
public import P.M23280
public import P.M68529

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w125904 (hH : w416668 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ w753192 : ℕ, c₂ ≤ w753192 ∧ ∀ cF : ℕ, w753192 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    Nonempty (w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps) := by
  obtain ⟨w809109, w916902, hL⟩ := w431584 hH c₂ hc₂
  obtain ⟨w591178, w772902, hC⟩ := w536798 hH c₂ hc₂
  refine ⟨max w809109 w591178, le_trans w916902 (le_max_left _ _), ?_⟩
  intro cF hcF
  obtain ⟨cS, hS⟩ := w892092 (L := L) c₂ cF (by omega)
  obtain ⟨c₁, hL'⟩ := hL cF (le_trans (le_max_left _ _) hcF)
  obtain ⟨c₃, hC'⟩ := hC cF (le_trans (le_max_right _ _) hcF)
  refine ⟨max cS (max c₁ c₃), ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp
  have w234599 : cS ≤ c := le_trans (le_max_left _ _) hc
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hc₃ : c₃ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨sc₂, hI⟩ := hS w sc g (w178017.w451918.mono w w234599 hyp.w654594) hyp.eta
  obtain ⟨lv⟩ := hL' c hc₁ w sc g σ κ iA w563421 S q J Θ X V Ps s hyp sc₂ hI
  have hK := hC' c hc₃ w sc g σ κ iA w563421 S q J Θ X V Ps s hyp sc₂ hI
  choose K hK using hK
  exact ⟨⟨sc₂, hI, lv, K, fun p hp ↦ (hK p hp).1, fun p hp ↦ (hK p hp).2.1, fun p hp ↦ (hK p hp).2.2⟩⟩

end w883580.Field.v690086.w993584
