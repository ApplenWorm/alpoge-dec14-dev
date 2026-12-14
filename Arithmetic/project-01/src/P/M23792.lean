import P.M01788

namespace w595962

open w807688 w313156

def w236962 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d k, k ≠ 0 → ∃ D A, w491250 g M d k D A

def w345441 : Prop := ∀ (K : w870640) (X : w589644 K) (σ : K →+* ℂ),
  ∃ (U : _) (t : Fin (dim X) → _) (u : _ →+ w300491 X σ), w236420 (U := U) t u

def w134734 : Prop := w345441 ∧
  (v878938 → w791771 ∧ w236962 ∧ ∀ g d, w148009 fun g' d' => g' = g ∧ d' ≤ d) ∧
    (w547078 → w377807 ∧ (w148009 fun _ _ => True) ∧ w301524)

end w595962
