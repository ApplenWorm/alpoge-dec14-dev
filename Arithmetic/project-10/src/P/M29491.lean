import P.M97818
import P.M85002
import P.M72671

namespace w439130.v599322
open E w846084

theorem w084775 (hL : w999802.w812626) (d t : ℕ) :
    w351061.w588642 d (1 / (t + 1)) (w289005 w761092 d t) :=
  w262421 w550384 hL w612993 d t

theorem w336316 (hL : w999802.w812626) (n : ℕ) :
    w351061.w481361 (1 / (n + 1)) (w351061.w719260 3 (10 ^ 6 * (n + 2)) : ℕ) :=
  w931549 w550384 hL w612993 n

theorem w804355 (hL : w999802.w812626) : w351061.w150466 ∧ w351061.w690085 :=
  ⟨w336316 hL, fun d t F _ _ hF x h0 h1 => (w084775 hL d t F hF x h0 h1).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((w778976 d t).le.trans
      (E.w980052.w834081 2 (Nat.sub_le _ 1)))) (zero_le_one.trans (v896959.w421693 F))))⟩

end w439130.v599322
