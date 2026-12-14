import P.M51804

namespace w439130.v262029.w451509.w139836.w042895
open w439130.w000119 w439130.E.w980052

private theorem w775227 (q t : ℕ) (hq : 3 ≤ q) : 20 ≤ w596753 q t := by
  unfold w596753 w246861
  calc (20 : ℕ) ≤ 6 * 1 * 4 * 1 := by norm_num
    _ ≤ 6 * (t + 1) * (q + 1) * (v692232.w697493 q + 1) := by gcongr <;> omega

theorem w043149 : w249072 := by
  intro d q t hq hm
  have hl : w596753 q t ≤ w413758 d q t := by unfold w413758; omega
  have hq' : q ≤ w413758 d q t := by unfold w413758; omega
  have hy : 20 ≤ w413758 d q t := (w775227 q t hq).trans hl
  have n := @w049637 0 (w413758 d q t) hy
  have L : w098372 0 (w413758 d q t) 0 (w596753 q t) := w397003 (hl.trans Nat.lt_two_pow_self.le)
  have Q : w098372 0 (w413758 d q t) 0 q := w397003 (hq'.trans Nat.lt_two_pow_self.le)
  have A : w098372 0 (w413758 d q t) 4 (v692232.w606390 q + 2) :=
    (((n 7).mul Q).add (n 39)).v558824 (by unfold v692232.w606390 v692232.w030278 v692232.w521774; omega)
  have M : w098372 0 (w413758 d q t) 6 (w697623 q t) := w397003 (by omega)
  have S : w098372 0 (w413758 d q t) 6 (2 ^ (2 * w697623 q t)) := Nat.pow_le_pow_right two_pos hm
  have T := (n 8).mul ((M.add (n 1)).pow 2)
  exact (((((n 2).mul (T.mul (L.add A))).add (n 1)).up.v994885 S).v558824
    (w773648 (2 * w697623 q t) (2 * (8 * (w697623 q t + 1) ^ 2 * (w596753 q t + (v692232.w606390 q + 2)))))).mono
    (by decide)

end w439130.v262029.w451509.w139836.w042895
