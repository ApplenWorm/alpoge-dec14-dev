import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.C.w409227

open WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K]
  {w352017 : WeierstrassCurve.Affine F} {w926680 : WeierstrassCurve.Affine K}

def w984794 (X : F → K) (Y : F → F → K)
    (w131407 : ∀ x y, w352017.Nonsingular x y → w926680.Nonsingular (X x) (Y x y)) : w352017.Point → w926680.Point
  | .zero => 0
  | .some x y h => .some (X x) (Y x y) (w131407 x y h)

theorem w018674 (X : F → K) (Y : F → F → K)
    (w131407 : ∀ x y, w352017.Nonsingular x y → w926680.Nonsingular (X x) (Y x y)) :
    w984794 X Y w131407 0 = 0 := rfl

theorem w099644 (X : F → K) (Y : F → F → K)
    (w131407 : ∀ x y, w352017.Nonsingular x y → w926680.Nonsingular (X x) (Y x y)) (x y : F)
    (h : w352017.Nonsingular x y) : w984794 X Y w131407 (.some x y h) = .some (X x) (Y x y) (w131407 x y h) := rfl

theorem w349629 [DecidableEq F] [DecidableEq K] (X : F → K) (Y : F → F → K) (L : F → K)
    (w131407 : ∀ x y, w352017.Nonsingular x y → w926680.Nonsingular (X x) (Y x y))
    (hneg : ∀ x y, Y x (w352017.negY x y) = w926680.negY (X x) (Y x y))
    (w909317 : Function.Injective X) (w425739 : ∀ x, Function.Injective (Y x))
    (w784412 : ∀ x1 w838305 w223984 y2, w352017.Equation x1 w223984 → w352017.Equation w838305 y2 →
      ¬(x1 = w838305 ∧ w223984 = w352017.negY w838305 y2) →
      w926680.slope (X x1) (X w838305) (Y x1 w223984) (Y w838305 y2) = L (w352017.slope x1 w838305 w223984 y2))
    (w577966 : ∀ x1 w838305 l, X (w352017.addX x1 w838305 l) = w926680.addX (X x1) (X w838305) (L l))
    (w864349 : ∀ x1 w838305 w223984 l,
      Y (w352017.addX x1 w838305 l) (w352017.addY x1 w838305 w223984 l) = w926680.addY (X x1) (X w838305) (Y x1 w223984) (L l))
    (P Q : w352017.Point) : w984794 X Y w131407 (P + Q) = w984794 X Y w131407 P + w984794 X Y w131407 Q := by
  rcases P with _ | ⟨x1, w223984, h1⟩ <;> rcases Q with _ | ⟨w838305, y2, h2⟩
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x1 = w838305 ∧ w223984 = w352017.negY w838305 y2
    · rw [Point.add_of_Y_eq hxy.1 hxy.2, w099644, w099644,
        Point.add_of_Y_eq (congrArg X hxy.1) (by rw [hxy.2, hxy.1, hneg])]
      rfl
    · have hxy' : ¬(X x1 = X w838305 ∧ Y x1 w223984 = w926680.negY (X w838305) (Y w838305 y2)) := by
        rintro ⟨hx, hy⟩
        have hx' := w909317 hx
        subst hx'
        exact hxy ⟨rfl, w425739 x1 (by rw [hy, hneg])⟩
      rw [Point.add_some hxy, w099644, w099644, w099644, Point.add_some hxy']
      simp only [Point.some.injEq]
      rw [w784412 x1 w838305 w223984 y2 h1.1 h2.1 hxy, w577966, w864349]
      exact ⟨rfl, rfl⟩

theorem w075566 (X : F → K) (Y : F → F → K)
    (w131407 : ∀ x y, w352017.Nonsingular x y → w926680.Nonsingular (X x) (Y x y))
    (w909317 : Function.Injective X) (w425739 : ∀ x, Function.Injective (Y x)) :
    Function.Injective (w984794 X Y w131407) := by
  rintro (_ | ⟨x1, w223984, h1⟩) (_ | ⟨w838305, y2, h2⟩) h
  · rfl
  · exact absurd h.symm (Point.some_ne_zero _)
  · exact absurd h (Point.some_ne_zero _)
  · simp only [w099644, Point.some.injEq] at h
    have hx := w909317 h.1
    subst hx
    have hy := w425739 x1 h.2
    subst hy
    rfl

end w733392.C.w409227
