import P.M44363
import P.M26075
import P.M73618
import P.M40786
import P.M70776
import P.M18430
import P.M58054

namespace w439130.v599322
open E v896959 E.w980052 w846084
open v298554 (w180281)

theorem w650241 {y c y' a : ℕ} (h : w098372 0 y c a) (le : y + c ≤ y') : w098372 0 y' 0 a :=
  le_trans h (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos le))

theorem w790401 {y i a : ℕ} (h : a ≤ 2 ^ i) (le : i ≤ y) : w098372 0 y 0 a :=
  w397003 (h.trans (Nat.pow_le_pow_right two_pos le))

theorem w878061 {y i a K : ℕ} (hy : 20 ≤ y) (ha : a ^ 2 ≤ 2 ^ i) (hi : i ≤ y)
    (hb : w098372 0 y 0 ((2 * a ^ 2) ^ a ^ 2)) (hK : w098372 0 y 0 K) :
        w098372 0 (y + 3 * i + 100) 0 (w497490.w472919 (a ^ 2) a K) := by
  have n := @w049637 0 y hy
  have one : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have b : w098372 0 y 0 (a ^ 2) := w790401 ha hi
  have A : w098372 0 y 0 a := b.v558824 (Nat.le_self_pow two_ne_zero a)
  have E := ((((n 100).mul (b.add (n 1))).mul hK).mul
      ((((((n (10 ^ 4)).mul (b.pow 2)).mul hb).mul hK).add (n 1)))).mono
    (c' := 20) (by decide)
  have Ab := (((n 4).mul A).mul (((n 5).add ((b.add (n 2)).mul E)).add ((n 2).mul b))).mono
      (c' := 30) (by decide)
  have H := w180281
    (((w180281 (n 3) (show 25 + a ^ 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega)).mul
      (w180281 E (show a ^ 2 + 2 ≤ 2 ^ (i + 5) by rw [pow_add]; omega))).mono
          (c' := 22) (by decide))
    (show 8 * a ^ 2 ≤ 2 ^ (i + 3) by rw [pow_add]; omega)
  have up : ∀ {c z : ℕ}, w098372 0 y c z → c ≤ 30 → w098372 0 (y + 2 * i + 30) 0 z :=
      fun h hc => w650241 h (by omega)
  have Y := (((((((up (n 7) (by decide)).mul (up A (by decide))).mul (w650241 H (by omega))).mul
    (up b (by decide))).mul ((up E (by decide)).pow 3)).mul ((up Ab le_rfl).pow 2))).mono (c' := 20)
        (by decide)
  have Z := w180281 Y (show 2 * a ^ 2 ≤ 2 ^ (i + 1) by rw [pow_add]; omega)
  have X := (((((n 100).mul b).mul A).mul (E.pow 3)).mul Ab).mono (c' := 40) (by decide)
  exact w650241 ((((w650241 X (show _ ≤ y + 3 * i + 60 by omega)).mul
      (w650241 Z (by omega))).add
    (w650241 (n 100) (by omega))).mono (c' := 4) (by decide)) (by omega)

end w439130.v599322
