import P.M26055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

def w561505 {K : Type} [Field K] {de : ℕ} (f : w247009 K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.v089970^[n] (w752720 x) = c • f.v089970^[m] (w752720 x)

def w790083 (de : ℕ) : Prop :=
  2 ≤ de → w524132 de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : w247009 K de) (T : Finset (Option K)),
        (∀ x ∈ T, w561505 f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end w018216
