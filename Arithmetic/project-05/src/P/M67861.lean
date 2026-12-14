import P.M42110
import P.M49628

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052 w439130.v298554

namespace w729233

theorem w375366 {h y y' c a : ℕ} (ha : w098372 h y c a) (hy : y ≤ y') : w098372 h y' c a :=
  ha.trans (w834081 (h + 2) (Nat.add_le_add_right hy c))

theorem w013999 (s q t : ℕ) (hq : 3 ≤ q) : 24 ≤ w246861 s q t :=
  calc 24 = 6 * 1 * 4 * 1 := rfl
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem w823153 (s q t : ℕ) : w265872 q t ≤ w246861 s q t :=
  calc 6 * q * (t + 1) = 6 * (t + 1) * q * 1 := by ring
    _ ≤ 6 * (t + 1) * (q + 1) * (s + 1) := by gcongr <;> omega

theorem w661402 (d q l : ℕ) : v692232.w671148 q l + 1 ≤ 2 ^ (d + q + l + 5) := by
  have h4 : 0 < 4 ^ ((l + v692232.w030278 q + 1) / 2) := by positivity
  have h : 4 ^ ((l + v692232.w030278 q + 1) / 2) ≤ 2 ^ (d + q + l + 5) := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    exact Nat.pow_le_pow_right two_pos (by unfold v692232.w030278; omega)
  unfold v692232.w671148
  omega

theorem w437398 {y q s l m : ℕ} (hy : 20 ≤ y) (hq : q ≤ y) (hl : l ≤ y) (hm : m + 1 ≤ 2 ^ (y + 5)) :
    w098372 0 y 20 (w701306 q s l m) := by
  have n := @w049637 0 y hy
  have Y : w098372 0 y 0 y := w397003 Nat.lt_two_pow_self.le
  have M : w098372 0 y 5 (m + 1) := w397003 hm
  show w098372 0 y 20 (4 * q * (m + 1) * (8 * (m + 1) ^ 2 * (l - (2 * s + 1))))
  exact ((((n 4).mul (Y.v558824 hq)).mul M).mul
    (((n 8).mul (M.pow 2)).mul (Y.v558824 ((Nat.sub_le l (2 * s + 1)).trans hl)))).mono (by decide)

theorem w873061 {y d q r : ℕ} (hy : 20 ≤ y) (hd : d ≤ y) (hq : q ≤ y) (hr : r ≤ y) :
    w098372 0 y 20 (w316249 d q r) := by
  have n := @w049637 0 y hy
  have Y : w098372 0 y 0 y := w397003 Nat.lt_two_pow_self.le
  have D := Y.v558824 hd
  have Q := Y.v558824 hq
  have R := Y.v558824 hr
  show w098372 0 y 20
    (100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + 100 * (d + 1) ^ 3)
  exact (((((n 100).mul ((Q.add (n 1)).pow 3)).mul (((D.add Q).add (n 2)).pow 2)).add
    (((n 100).mul D).mul ((R.add (n 1)).pow 4))).add ((n 100).mul ((D.add (n 1)).pow 3))).mono (by decide)

end w729233

open w729233 in
theorem w974396 : w729233 := by
  intro d q t hq _ ha K
  have hl : 24 ≤ w596753 q t := w013999 _ q t hq
  have hr : w265872 q t ≤ w596753 q t := w823153 _ q t
  have hy : 20 ≤ w413758 d q t := by unfold w413758; omega
  have hd : d ≤ w413758 d q t := by unfold w413758; omega
  have hq' : q ≤ w413758 d q t := by unfold w413758; omega
  have hl' : w596753 q t ≤ w413758 d q t := by unfold w413758; omega
  have hy' : 20 ≤ 4 * w413758 d q t + 130 := by omega
  have hb : w413758 d q t ≤ 4 * w413758 d q t + 130 := by omega
  have ha' : w244532 d q t ^ 4 ≤ 2 ^ (4 * w413758 d q t + 130) :=
    ha.trans (Nat.pow_le_pow_right two_pos (by omega))
  have O := w375366 (w393331 (le_add_right hy) K.w340776).w340776 (by omega :
    w413758 d q t + (100 + 30) ≤ 4 * w413758 d q t + 130)
  have J := w090627 hy' ha' O
  have n := @w049637 1 _ hy'
  have Q := (J.add (n 1)).mul O
  have A := w375366 (w437398 (s := v692232.w697493 q) hy hq' hl'
    (w661402 d q (w596753 q t))).up hb
  have C := w375366 (w873061 hy hd hq' (hr.trans hl')).up hb
  have D : w098372 1 (4 * w413758 d q t + 130) 0 d :=
    (w397003 Nat.lt_two_pow_self.le).v558824 (hd.trans hb)
  have X := ((n 3).mul A).add ((n 8).mul D)
  exact ((((((X.add ((n 2).mul Q)).add (n 1)).mul C).add J).add Q).add (n 1)).mono (by decide)

end w439130.v262029.w451509.w139836.w042895
