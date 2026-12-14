import P.M03585

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

def w195000 : Prop :=
  w524132 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def w931068 (de : ℕ) : Prop :=
  2 ≤ de → w524132 de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (x : Option K),
    ¬ w561505 f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ w633609 f x

end w018216
