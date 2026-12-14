module

public import P.M97227

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w198344.w499528
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584 w883580.Field.v690086.w993584.w198344

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w771882 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {k : w328301}
    (hk : ∀ γ, w205776 k (X γ) = w367733 w X pos W γ) (t : κ → ℝ≥0) :
    k • w233149 w p X pos t = w392675 (w.A.res p.1.P) (fun α => w487558 p (w367733 w X pos W (pos α))) t := by
  unfold w233149 w392675
  rw [w093033]
  congr 1
  funext α
  have hloc : Loc (w487558 p (X (pos α))) := by
    obtain ⟨I, hI⟩ := hG.w297900.1
    exact ⟨I, fun a b h => congrArg (fun z => p.1.ι (w136914 (w.v072991 1) z)) (congrFun (hI h) (pos α))⟩
  rw [smul_comm, w700113 k hloc]
  beta_reduce
  rw [← hk (pos α)]
  rfl

end w883580.Field.v690086.w993584.w198344.w499528
