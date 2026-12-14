import Mathlib

namespace w439130.w208215

theorem ev {A : Type} [CommRing A] (two : (2 : A) = 0) (n : ℕ) [n.AtLeastTwo] (h : n % 2 = 0) :
    (ofNat(n) : A) = 0 := by
  have e : (ofNat(n) : A) = ((n : ℕ) : A) := rfl
  rw [e, show n = 2 * (n / 2) by omega, Nat.cast_mul, Nat.cast_ofNat, two, zero_mul]

macro "c2 " t:term ", " e:term : tactic => `(tactic| linear_combination (norm := (ring_nf <;> simp (disch := decide) only [ev $t, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero, sub_self, zero_sub])) $e:term)

example {A : Type} [CommRing A] (two : (2 : A) = 0) (x y z : A) (e : x = y + z) : (x + y) ^ 4 = z ^ 4 := by
  c2 two, (x + y + z) ^ 3 * e
example {A : Type} [CommRing A] (two : (2 : A) = 0) (x y : A) : (x + y) ^ 8 + 3 = x ^ 8 - y ^ 8 + 1 := by
  c2 two, two

end w439130.w208215
