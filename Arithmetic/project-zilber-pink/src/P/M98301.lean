module
public import P.M97227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w558038
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w158138 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301} {w554734 w628812 : w036615}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (w074345 : ∀ α, w205776 k (W α) = W α)
    (hBX : w554734.Is (fun o α => X (pos α) o)) (w739831 : w628812.Is (fun o α => W α o))
    (w063057 : w628812.w490609 (fun o γ => X γ o))
    (w617189 : w554734.w490609 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ w530770 (w628812.top (w.A.res p.1.P)) (w233149 w p X pos t) := by
  have w300802 : Indep (fun o γ => X γ o) (fun o α => W α o) := (w250976.1 hG.w650407).2.2
  have w220495 : ∀ α, w530770 (w628812.top (w.A.res p.1.P)) (t α • w851296 (w.A.res p.1.P) (w487558 p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (w487558 p (X (pos α))) := by
      refine w300802.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [w487558, w178017.w623945, h1]
    rw [w739831.top, w659468, (w878789 hI).2, mul_zero]
  have hsum := w667358 (w628812.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • w851296 (w.A.res p.1.P) (w487558 p (X (pos α))))
  simp only [w220495, Finset.sum_const_zero] at hsum
  simpa [w233149, w392675] using hsum

end w883580.Field.v690086.w993584.w198344.w558038
