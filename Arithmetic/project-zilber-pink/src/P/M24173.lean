module
public import P.M97227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w540824
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w866862 (hH : w416668 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478)
      (X : ∀ γ, w131897 → w778835 w.D (w340002 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → w131897 → w778835 w.D ω),
      w896872 K w340002 a Λ X pos ω W →
    ∀ (k : w328301) (w554734 w628812 : w036615), (∀ γ, w205776 k (X γ) = w367733 w X pos W γ) → (∀ α, w205776 k (W α) = W α) →
      w554734.Is (fun o α => X (pos α) o) → w628812.Is (fun o α => W α o) → w628812.w490609 (fun o γ => X γ o) →
      w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      k • w.w420401 p (Λ.v749107 X) = w.w420401 p (Λ.v749107 (w367733 w X pos W)) := by
  classical
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 w012985 w074345 _ _ _ _
  have w815779 : ∀ γ, w369767 (X γ) := (w834876.mp hG.w297900).1
  have w573381 : k • Λ.v749107 X = Λ.v749107 (w367733 w X pos W) := by
    simp only [w178017.w889322.v749107, w093033]
    congr 1
    funext γ
    rw [Λ.eqv γ k (X γ) (w815779 γ), w012985 γ]
  rw [← w573381, w058570.v050755, w058570.v050755, v166225.w925127]

end w883580.Field.v690086.w993584.w198344.w540824
