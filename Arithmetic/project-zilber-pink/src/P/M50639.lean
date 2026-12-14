module
public import P.M44372
public import P.M70160
public import P.M55214
public import P.M23714

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
namespace w115451
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w998885 {w : w178017 L} {ω : v052466} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {B B' e e' : ℝ} (h : w.v753664 ω S n a β q B e) (hB : B ≤ B') (he : e ≤ e') : w.v753664 ω S n a β q B' e' :=
  fun X hX => (h X hX).mono hB he

end w115451
end w883580.Field.v690086
