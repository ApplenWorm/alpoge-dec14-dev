module
public import P.M26888
public import P.M29030

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open scoped NNReal NumberField

namespace w883580.Field.v690086.w993584.w529625.w249585

open w357961 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w010739 (p : v921748 L) : ℝ≥0 := (((p.1.P : ℕ) ^ (w852458 p - 1) : ℕ) : ℝ≥0)

theorem w409116 (p : v921748 L) : (w010739 p : ℝ) = w998438 p := by
  simp [w010739, w998438, w147085]

theorem w131027 (p : v921748 L) : 1 ≤ w998438 p := (w093324.w573806 p).1

theorem w586972 {L' : Type} [w694147 L'] {x x' : w560912 L'} (h : w560912.w880964 x x') (t : ℝ≥0) :
    w560912.w880964 (t • x) (t • x') := by
  unfold w560912.w880964 at *
  rw [← w658576, h, w903466.v171606]

theorem w426290 {L' : Type} [w694147 L'] {x x' z : w560912 L'} (h : w560912.w746031 x x' z) (t : ℝ≥0) :
    w560912.w746031 (t • x) (t • x') z := by
  intro a
  have h' := h a
  unfold w560912.w911999 at *
  rw [w659468, w659468, ← mul_add, h', mul_zero]

theorem w986281 {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ 2 ≤ B ^ 2) : a ≤ B := by
  nlinarith

end w883580.Field.v690086.w993584.w529625.w249585
