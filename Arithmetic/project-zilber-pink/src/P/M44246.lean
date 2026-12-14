module
public import P.M97227
import P.M49789
import P.M60858
import P.M74183
import P.M88747
import P.M51880
import P.M34458
import P.M98724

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

theorem w290200 (hH : w416668 L) :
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
      w530770 (w.w420401 p (Λ.v749107 X)) (w628812.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ X pos ω _ W hG k w554734 w628812 _ _ _ w739831 w063057 _
  haveI : w.W.IsDense := Ext.w175832 _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := w115140.w882778 hG.w650407
  have hfix : v050344 (fun o γ => X γ o) (Λ.v749107 X) := by
    intro g' hg
    unfold w178017.w889322.v749107
    rw [w093033]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((w834876.1 hG.w297900).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : w530770 (Λ.v749107 X) (w628812.top w.W) = 0 := by
    rw [w739831.top]
    exact (w075432 hind hfix).2
  have hk : w560912.w746031 (w628812.top w.W) (w628812.v480196 w.W) (Λ.v749107 X) := w036615.w043260 (v050344.v187697 hfix w063057)
  have hu : w950391 w.tov166225 (w628812.top w.W) := by
    rw [w739831.top]
    exact w690848 w739831.v807956
  have hr : w560912.w880964 (w.w420401 p (w628812.top w.W)) (w.w420401 p (w628812.v480196 w.W)) := by
    simpa using w122012 w.tov166225 p w628812 1
  have w418967 := (w965826 w.tov166225 p hu (w242078 w628812) (w036615.w224517 w628812) (w036615.w224517 w628812) hk hr).2.1
  rw [← w459508 w.tov166225 p w628812, w418967, h0]

end w883580.Field.v690086.w993584.w198344.w540824
