module

public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

def w974681 (sc : w816080) {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → ℕ → ℝ → ℝ≥0) {q : σ → ℕ}
    [∀ α, NeZero (q α)] (y : w889322 w (∀ α, ZMod (q α))) (lo U δ : ℝ) : Prop :=
  ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) →
    ∀ J : ∀ α, w.w514595 sc (Q α) (p α),
      Le w961946 (w889322.v361912 fun α => (J α).tow223076.tow889322) y (δ * Real.sqrt (Fintype.card σ))

end w920300.w648824
