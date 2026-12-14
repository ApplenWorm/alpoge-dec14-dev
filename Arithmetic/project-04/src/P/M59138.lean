import P.M28670
import P.M72515

namespace w439130.w101341

open V.w618655 v518328 w402975

theorem w581994 (mono : w680124.w504285) {m : ℕ} (hm : 16 ≤ m) (levels : w057328 fun n => n * 2 ^ 2 ^ (n + 12))
    {P : (ℕ → ℕ) → Prop} (step : ∀ G G', Lift G G' → w659887 G → P G') :
    (w900408 fun g => ack (m + 3) (g + 5)) ∧ (w659887 fun g => ack (m + 5) (g + 5)) ∧
      P fun g => ack (m + 5) (g + 5) := by
  have k := w680124.w747633 hm
  have k' := w680124.w747633 (hm.trans m.le_succ)
  have hK' : w767388 (ack (m + 1))^[5] := w660315 (by omega)
  have up : ∀ b, w126701 (ack m)^[5] b ≤ (ack (m + 1))^[5] b := w258389 (by omega) fun _ => le_rfl
  have top : ∀ b, w126701 (w126701 (w126701 (ack (m + 1))^[5])) b ≤ ack (m + 5) (b + 5) := fun b =>
    (w258389 (by omega) (w258389 (by omega) (w258389 (m := m + 1) (by omega) fun _ => le_rfl)) b).trans
      (w680124.w412452 _ b)
  have two := w680124.w468199 (m := m) (by omega)
  have le := w680124.w414964 mono hm
  have mid := hK'.w111181 (i := 2) (by norm_num)
  generalize w126701 (ack m)^[5] = G at *
  generalize (ack (m + 1))^[5] = K at *
  have hG := k.good
  have w379032 := hG.w858901 1 fun _ h => w592110 levels (fun n hn => Nat.mul_pos hn (Nat.two_pow_pos _))
    (fun n => hG.up (hG.v904578 (hG.w016201 5 n) (hG.w089393 (hG.w089393 (hG.v707039 (hG.w016201 2 n)
      (le_trans (by norm_num) (hG.w397981 n)))))) (by norm_num)) h (le.at hG 1)
  have hH := k'.good.w126701
  have w613781 := hH.w858901 0 fun _ h => w310231 k'.good k'.good.w464388 h k'.w727006 k'.w691511
    (w379032 _ fun b => (hG.1.iterate_le_of_le up _ b).trans (mid b))
  exact ⟨w379032.next hG (by norm_num) _ two, w613781.next hH (by norm_num) _ top,
    (hH.w858901 1 fun _ h => step _ _ h (w613781.at hH 1)).next hH (by norm_num) _ top⟩

end w439130.w101341
