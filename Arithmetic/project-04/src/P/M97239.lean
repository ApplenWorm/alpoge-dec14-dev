import P.M59138
import P.M13895
import P.M25587
import P.M54498
import P.M50683
import P.M08862
import P.M51942
import P.M33423
import P.M51526
import P.M76159
import P.M31601
import P.M11986
import P.M98780

namespace w439130.w101341

open V.w052580

theorem w846923 (h : w206550 fun n => 2 ^ 2 ^ (n + 12)) : w206673 ∧ w733592 ∧ w772194 := by
  have w641148 := w256568 w665327
  obtain ⟨field, point, hyp⟩ := w581994 w680124.w107715 (le_refl 16)
    (w309401 _ (fun _ => Nat.two_pow_pos _) h)
    (w772872 w054796 w772194.v795747.w594052 w641148)
  exact ⟨fun g M r e B X hd hX ne gen => field g M r B _ X hd hX ne fun n₀ =>
      w713605 w641148 M r e X B n₀ (fun j => (hd.2.1 j).1) gen,
    fun g M r e B hd F _ _ y hy ne => (point g M r B _ hd F y hy ne).imp_right fun ⟨X, a, b, c, d, no⟩ =>
      ⟨X, a, b, c, d, fun gen => no (w713605 w641148 M r e X B a (fun j => (hd.2.1 j).1) gen)⟩, hyp⟩

theorem v355417 : w824234.w945519 :=
  w824234.w180213 w545722 w563051

theorem w688782 : v287062 := w216024 v355417

end w439130.w101341
