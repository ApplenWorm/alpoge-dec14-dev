module
public import P.M68006

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w916805

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} (w488775 : w022412 I w788604)

theorem w160123 : w488775.v184954 w488775.D.c₀ = w488775.w910697.v749107 X := by
  have hX : w488775.D.w248530 w488775.D.c₀ = X x := by
    funext o
    have h0 : w488775.D.ul w488775.D.c₀ = 0 := w488775.D.w486850
    show w251105 _ (w488775.D.w696289.X o) (w488775.D.ul w488775.D.c₀ * _) = X x o
    rw [h0, zero_mul, w488775.hD.2.2.1]
    funext j
    simp [w251105, w909024]
  show w488775.w910697.v749107 (Function.update X x (w488775.D.w248530 w488775.D.c₀)) = w488775.w910697.v749107 X
  rw [hX, Function.update_eq_self]

end w916805

end w883580.Field.v690086.w993584
