module
public import P.M20765

@[expose] public section

namespace w439130.v262029.w988133.v477383
open w439130.V.v817492 w439130.One

def w412083 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def w964574 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + w888162 N s' W ≤ w412083 a g ∧ w085921 N g W D l' ≤ w412083 a g ∧
    2 * (w326601 N g W D l' + 1) * (w888162 N s' W * w085921 N g W D l' + 1) ≤ w412083 a g ∧
    w410924 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ w412083 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ w412083 a g ∧
    w412083 a g ≤ w522146 a g

def w772428 : Prop := w524929 → w459132 → w788669 → w103119 → w995937 → w964574 →
  w055664

end w439130.v262029.w988133.v477383
