module
public import P.M07643

@[expose] public section

namespace w439130.v262029.v131027

open w387988

def w115892 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def w982342 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → w158996 w115892 p

def w030881 : Prop := w293809 → w982342

end w439130.v262029.v131027
