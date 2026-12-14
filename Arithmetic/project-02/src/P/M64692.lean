import P.M62789

noncomputable section

namespace w439130.w893729.Loc

open Module w902588 Val
open scoped NNReal Classical

theorem w274674 : w904589 := by
  intro T L Ω F _ _ _ _ _ _ t₀ hB X b S M hM β a h
  have hC := T.w537204.w482450
  have w806244 := T.loc.w672110 L Ω F t₀ hB X b
  obtain ⟨u, u0, u1, -, w780697⟩ := (T.w537204.form.w702814 L Ω F t₀ hB X b S M hM β 1 (X.D a)).2.2.2
  have e := w780697 (by
    rw [w289150.w393737, zpow_one]
    exact ((w806244.1 _ _ (w806244.2 S M.tow815563 hM.tow398337 _).1).2 a).trans h.2.1)
  rw [zpow_one, zpow_one, mul_comm, T.loc.w753029 L Ω F t₀ hB X b S M hM _ a h.2.1] at e
  obtain ⟨w586492, g1⟩ := (T.loc.skel L S).2.2.1 β
  rw [(T.loc.skel L S).2.1] at g1
  rw [e]
  refine ⟨fun h1 => ?_, fun hn h1 => ?_⟩
  · have d0 : (S.X β.1).D (M.red β.1 a) ≠ 0 :=
      (S.X β.1).w489988 hC.w041664 hC.w348956 hC.w302471 β.2 h1
    refine ⟨mul_ne_zero (mul_ne_zero d0 w586492) u0, ?_⟩
    rw [hC.w633397 _ _ _ _ _ (mul_ne_zero d0 w586492) u0, hC.w633397 _ _ _ _ _ d0 w586492, u1, g1, hC.w381394 _ _ _ _ _ h1]
    split_ifs <;> simp
  · obtain ⟨-, -, -, -, c1, c2, -, -, w915672, -⟩ := T.w537204.w633478 L _ (S.X β.1) β.2 _ (β.2.w768506 hC.w477299)
    have := (w915672 1 1 ((S.X β.1).D (M.red β.1 a))).mpr ((c1 _ _).mpr fun l hl => by
      rw [zpow_one, c2, (c1 2 _).mp h1 _ (by omega), mul_zero])
    rw [if_pos hn] at g1
    exact β.2.w826404 (by omega) (β.2.w058150 hC.w633397 (β.2.w058150 hC.w633397 this (.inr g1.ge)) (.inr u1.ge))

end w439130.w893729.Loc
