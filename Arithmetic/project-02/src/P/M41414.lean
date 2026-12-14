import P.M21367
import P.M75159

namespace w439130.Flat.One
open w439130.w906888 w439130.w000119 w439130.w000119.v692232

structure w836271 : Prop where
  line : w079904
  extend : w865493
  first : w214927
  second : w720693
  values : w892214
  formula : w534106
  w571189 : w154991
  base : w769395
  finite : w988227
  infinite : w686136
  w903181 : w043450
  cover : w274618
  slope : w476934

theorem w874253 (h : w076058) (s : w836271) (w392772 : v033979.w181458) (hc : w362283)
    (hb : w890842) (hr : w407550) (cert : w316428 3 (w697493 3) (w671148 3) (w634447 3))
    {E : ℕ → ℕ} {B : ℕ → ℕ → ℕ → ℕ} (hE : ∀ n, 0 < n → 2 ≤ E n)
    (hB : ∀ n a, 0 < n → n ≤ a → w806389 (E n) n a (B n a)) :
    w915987 w070576 (fun t => w965443 (B (order (t + 1)) (7 * v655071 (t + 1))) (v838020 (t + 1)) + w070576 t)
      fun t => E (order (t + 1)) :=
  have element := h.element (h.w023846 h.w061424 h.conductor) hb
  have form := s.formula (h.w302998 element (h.arch hc) (h.place hb hr)) h.w199037
    (s.values h.ring (h.values h.ring (h.w611455 hc)) (h.w611455 hc) (s.line hb hr)) (s.first s.extend)
    s.second
  s.slope (s.cover element (s.base hb) (s.finite (w392772 hc)) (s.infinite hb) s.w903181 s.w571189 cert) _
    (fun t => w965443 (B (order (t + 1)) (7 * v655071 (t + 1)))) (fun _ => hE _ (Nat.succ_pos _)) fun t =>
      have three : 3 ≤ v655071 (t + 1) := le_max_of_le_left (by
        have : 0 < w484530 (t + 1) ^ 2 := pow_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) 2
        omega)
      form _ _ _ _ (two_pos.trans_le (hE _ (Nat.succ_pos _))) (Nat.succ_pos _) three (hB _ _ (Nat.succ_pos _)
        ((le_max_right _ _).trans (Nat.le_mul_of_pos_left _ (by norm_num))))

end w439130.Flat.One
