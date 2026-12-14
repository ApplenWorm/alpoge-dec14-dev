import P.M72515
import P.M13895
import P.M96457
import P.M52909
import P.M09770
import P.M06151
import P.M32533
import P.M50308
import P.M20155
import P.M52868
import P.M78236
import P.M41032
import P.M33793
import P.M67662
import P.M21119
import P.M69403
import P.M61857
import P.M37723
import P.M39539
import P.M82384
import P.M51526
import P.M76159

namespace w439130.w680124

open V.w052580 w824234

theorem v538031 : v752461 := w660083 w107715 (le_refl 16)

theorem w284468 : w037448 :=
  w610871 w054796 w563051 w665327

theorem w555940 : w872232 := w901016 w735244
  (w572269 w404966 w058681 w106373
    w214104 w154254 w230912) w284468

theorem w846923 (h : v405209 fun n => ack 9 (n + 1)) :
    (w206673 ∧ w733592 ∧ w772194 ∧ v693855) ∧ w659887 fun g => ack 21 (g + 5) := by
  obtain ⟨field, point, image⟩ := w353519 w107715 (by norm_num : 9 ≤ 16) le_rfl
    (w309401 _ (fun _ => ack_pos _ _) h)
  exact ⟨⟨fun g M X hM hX gen => field g M X hM hX fun _ => w555940 M X gen,
    fun g M hM F _ _ y hy => (point g M hM F y hy).imp_right fun ⟨X, a, b, c, d, e⟩ =>
      ⟨X, a, b, c, d, fun gen => e (w555940 M X gen)⟩,
    w772872 w284468 (w816430 w772194.w594052 w284468)
      (w877384 w772194.w036514 w284468) _ point,
    image (w180213 w545722 w563051) w555940⟩, point⟩

theorem w688782 : ∃ (M g : ℕ) (X : v518328.w379801 M), 0 < X.n ∧ M ≤ g ∧ X.v074912 g ∧ w776944 ℚ X.K X.n :=
  w738091 (w180213 w545722 w563051) w035857
    w314141

end w439130.w680124
