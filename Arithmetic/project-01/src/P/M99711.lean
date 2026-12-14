import P.M03585

set_option autoImplicit false

namespace w616241
open w018216

def const (de : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ 2 ^ (16 * de) ^ 300

def w093412 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
    (∀ x ∈ T, w633609 f x ≤ size f / ((const de * Module.finrank ℚ K ^ 1080 : ℕ) : ℝ)) →
      T.card ≤ const de * Module.finrank ℚ K ^ 1080

def w878797 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
    (∀ x ∈ T, w561505 f x) → T.card ≤ const de * Module.finrank ℚ K ^ 1080

def w783654 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ const 4 * Module.finrank ℚ K ^ 1080

def w919775 : Prop :=
  ∀ de : ℕ, 2 ≤ de → ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (x : Option K),
    ¬ w561505 f x → size f / (de : ℝ) ^ (const de * Module.finrank ℚ K ^ 1080) ≤ w633609 f x

end w616241
