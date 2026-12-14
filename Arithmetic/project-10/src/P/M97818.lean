import P.M26873
import P.M40335
import P.M51728
import P.M71358
import P.M22551
import P.M96272
import P.M58054

namespace w439130.v599322
open E w846084

section
variable (hS : w158538 w892680) (hL : w999802.w812626)
include hS hL

theorem w586686 : v298554.w877623 v285448 w761092 :=
  v298554.w213371 _ (w949381.w391179.w711865 w949381.w391179.w718524 hS _ (w763049 (w844262 hL)))

variable (hC : w616844 v692232.v356608 v692232.w053105 w634447)
include hC

theorem w262421 (d t : ℕ) : w351061.w588642 d (1 / (t + 1)) (w289005 w761092 d t) :=
  w742652 hC _ (w586686 hS hL) d t

theorem w931549 (n : ℕ) : w351061.w481361 (1 / (n + 1)) (w351061.w719260 3 (10 ^ 6 * (n + 2)) : ℕ) := by
  have e : 5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 10 ^ 6 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := w767240 n _ _ (w778976 1 n) (w262421 hS hL hC 1 n)
  rwa [e] at h
end

end w439130.v599322
