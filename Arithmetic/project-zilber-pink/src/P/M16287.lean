import P.M00159
import P.M62718

set_option autoImplicit false
namespace w299695.U
open w810138

theorem w312980 (key : w369628) (lv : w681056) (par : w410146) (down : w825979) (w730706 : w980537) (w774360 : w908667) (cut : w602770) (good : w101002) (w062138 : w832704) (w525304 : w753229) :
    w399838.B.w155607 := fun g M hM hd => by
  obtain ⟨bM, w285131⟩ := w914996 hM hd
  obtain ⟨w702372, eq, -⟩ := w774360.1 g M 0 hM hd
  have w747348 : E 1 M ≤ w927159 M := (w435526 1 M).trans (ack_le_ack le_rfl (by omega))
  have t := w730706 g M _ (fun e => ack 6 (e + M + 40)) w702372 eq ((bM.E 1).mono w747348)
    ((w938564 bM (Le.pow (Le.v570375 le_rfl) (Le.mul Le.v952775 (Le.v570375 w285131)))).trans w747348)
    (fun a b h => ack_le_ack le_rfl (by omega)) (fun x => le_trans (by omega) (lt_ack_right 6 _).le)
    (w227120 key lv par down w774360 hM hd)
  have w113447 := good g M hM hd
  have t' := w525304 g M _ (w718892 _ (w113447.low.trans w113447.le.1)) (w062138 g M _ w113447)
  rw [w579519, w579519] at t'
  refine ⟨w702372, t', fun δ V hc => ?_⟩
  obtain ⟨a, b, c⟩ := t δ V hc
  have n : ((fun e => E 1 (ack 6 (e + M + 40)))^[w927159 M + 2] (δ + w927159 M + 1)) ^ 2 ≤ ack 8 (δ + M) := by
    have mk : M ≤ w927159 M := (w633640 1 M).trans w747348
    have it : ∀ y, w524132 y → M ≤ y → ∀ n, A 1 y (5 * n) ((fun e => E 1 (ack 6 (e + M + 40)))^[n] y) := fun y w739879 my n => by
      induction n with
      | zero => exact A.v570375 le_rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact A.w926895 w739879 (A.v602622 w739879 (Le.add (Le.add (Le.v570375 ih) (Le.v570375 (A.v570375 my))) Le.v952775)).v350253
    have my : M ≤ δ + w927159 M + 1 := mk.trans ((Nat.le_add_left _ δ).trans (Nat.le_succ _))
    have h1 := A.v602622 (bM.mono my) (Le.pow (Le.v570375 (it _ (bM.mono my) my (w927159 M + 2))) (Le.v952775 (a := 2)))
    refine h1.trans ?_
    have w279451 : w524132 (δ + M) := bM.mono (Nat.le_add_left _ _)
    have w646428 : A 0 (δ + M) 3 (w927159 M) := (A.v602622 w279451 (Le.add (Le.v570375 (A.v570375 (Nat.le_add_left M δ))) Le.v952775)).v350253
    have h2 : A 0 (δ + M) 5 (δ + w927159 M + 1 + (5 * (w927159 M + 2) + 2)) :=
      A.v602622 w279451 (Le.add (Le.add (Le.add (Le.v570375 (A.v570375 (Nat.le_add_right δ M))) (Le.v570375 w646428)) Le.v952775)
        (Le.add (Le.mul Le.v952775 (Le.add (Le.v570375 w646428) Le.v952775)) Le.v952775))
    generalize δ + w927159 M + 1 + (5 * (w927159 M + 2) + 2) = z at h2 ⊢
    obtain ⟨w, hw⟩ : ∃ w, δ + M = w + 1 + 1 := ⟨δ + M - 2, by have : 65536 ≤ δ + M := w279451; omega⟩
    rw [hw] at h2 ⊢
    refine w118797 7 (h2.trans ((ack_le_ack (show 0 + 6 ≤ 7 by norm_num) le_rfl).trans (w118797 7 ?_)))
    exact le_trans (by omega) (add_lt_ack (7 + 1) w).le
  replace n := (Nat.le_self_pow two_ne_zero _).trans n
  have w279451 : w524132 (δ + M) := bM.mono (Nat.le_add_left _ _)
  have m1 : A 2 (δ + M) 1 (M ^ (2 * g)) := (w938564 bM (Le.pow (Le.v570375 le_rfl) (Le.mul Le.v952775 (Le.v570375 w285131)))).trans ((w435526 1 M).trans
    ((ack_le_ack (show 5 ≤ 7 by norm_num) le_rfl).trans (w118797 7 (le_trans (by omega) (add_lt_ack (7 + 1) (δ + M)).le))))
  refine ⟨a, b.trans (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 3))), fun W hW => ?_⟩
  obtain ⟨𝒢, g1, g2⟩ := cut g M _ _ W w702372 (A.w641148 w279451) m1 (n.trans (ack_le_ack le_rfl (Nat.le_add_right _ 1))) hW.1 (c W hW)
  exact ⟨𝒢, fun P p => ⟨(g1 P p).1.imp fun _ h => ⟨h.1.trans (A.v357555 w279451 le_rfl), h.2⟩, (g1 P p).2⟩, g2⟩

end w299695.U
