import P.M88545
import P.M13954
import P.M93970
import P.M12511
import P.M94222
import P.M35658
import P.M72072

namespace w439130.w276051.w566011

open w351061 w387988 w278989

theorem w900989 : w086084 w676516 := fun f hf H n h2 hH =>
  w859866.w451509.w372096 _ n f hf rfl H h2 hH

theorem w247287 {M : ℕ → ℕ → ℕ} (hM : w086084 M) : w491193 (M 3 15) := by
  intro f hf h3 H h2 hH a b hab w713276
  have w152520 : 0 ≤ H := zero_le_two.trans h2
  have h := hM f hf ⌊H⌋₊ 15 (Nat.le_floor (by exact_mod_cast h2)) (fun i => by
    rw [Int.natCast_floor_eq_floor w152520, Int.le_floor, Int.cast_abs]
    exact hH i) a b hab w713276
  rw [h3, show (((3 : ℕ) : ℝ) - 1 - 1 / (((15 : ℕ) : ℝ) + 1)) = 3 - 1 - 1 / 16 by norm_num] at h
  rw [Real.rpow_natCast]
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le w152520) _)
    (Nat.cast_nonneg _))

theorem w182257 :
    w213732 (w912556 (w363232.w704592 49)
      (w000636.w102556 w363232.w636332)) :=
  w503521 _ _ w242242.w588901 (w000636.w498479 w363232.w361997)

theorem w315237 :
    w205847 (w572541 (w363232.w704592 49)
      (w000636.w659094 w363232.w636332 1 3)) :=
  w533070 _ _ w242242.w588901
    (w000636.w082932 w363232.w361997 1 3 le_rfl)

theorem w983321 :
    w614345 (w716031 (w363232.w704592 49) (w676516 3 15)) :=
  w975071 _ _ w242242.w588901 (w247287 w900989)

theorem w385083 :
    w103685 (max (w206840.w693005 w331680.w861658 2) 2) :=
  w244099 _ w331680.w375754

theorem w681708 :
    w445058 (max (w206840.w693005 w331680.w861658 2) 2) :=
  w988781 _ w331680.w375754

theorem w835251 :
    w158974 (w883260 w363232.w636332 w165611.w451509.w506014
      (w033135 w491117)) :=
  w387562 _ _ w363232.w361997 w165611.w451509.w905421

theorem w623075 :
    w230569 (w883260 w363232.w636332 w165611.w451509.w506014
      (w033135 w491117)) :=
  w412572 _ _ w363232.w361997 w165611.w451509.w905421

theorem w208610 :
    w082134 (w545475 w784345) fun d H => d * w240594 d H :=
  w274262 _ w038823 w703637.w933203

theorem w413449 :
    w843974 (w047948 w676516) (w909935 w676516) :=
  w071513 w900989

theorem w365299 : w337949 (w257332 w676516) :=
  w926829 w900989

theorem w580916 : w750167 (w565962 w676516) :=
  w779926 w900989

end w439130.w276051.w566011
