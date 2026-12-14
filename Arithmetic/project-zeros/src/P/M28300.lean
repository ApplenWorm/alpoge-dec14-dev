module

public import P.M23841
public import P.M84489

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w297195 {N k M : ℕ} (f : Fin N → ℤ → ℕ) {h η : ℝ} (hh : 0 < h) (r : ℕ)
    (β : Fin N × Fin k × Fin M) (i : Fin (r + 1)) (D : ℕ) (Θ : ℝ) (α m : ℕ) :
    w538708 (slice D Θ (w599257 (n := k) f h η r h β i) α) h η m =
      w538708 (slice D Θ (w599257 (n := k) f 1 η r 1 β i) α) 1 η m := by
  have e : slice D Θ (w599257 (n := k) f h η r h β i) α =
      fun j μ => slice D Θ (w599257 (n := k) f 1 η r 1 β i) α j (μ / h) := by
    funext j μ
    simp only [slice, w967061 f hh η r β i j μ]
  rw [e, w291947 _ hh]

end w920300.v493898
