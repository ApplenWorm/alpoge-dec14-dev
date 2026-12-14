module

public import P.M97227
public import P.M69160
public import P.M44757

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

theorem w816260 {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ}
    {Λ : w.w889322 sc ν w340002 a w257478} {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → w131897 → w778835 w.D ω} (hG : w896872 K w340002 a Λ X pos ω W) {w554734 : w036615} (hBX : w554734.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    w392675 (w.A.res p.1.P) (fun α o => w487558 p (X (pos α)) o + w487558 p (W α) o) t ⊞₂ w554734.top (w.A.res p.1.P) =
      w392675 (w.A.res p.1.P) (fun α => w487558 p (W α)) t ⊞₂ w554734.top (w.A.res p.1.P) := by
  rw [← w468100.w030482 hG hBX t _ (Or.inl rfl),
    ← w468100.w030482 hG hBX t _ (Or.inr rfl), w468100.w405238 hG hBX t ht]

end w883580.Field.v690086.w993584.w198344.w499528
