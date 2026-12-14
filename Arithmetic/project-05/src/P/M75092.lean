module
public import P.M53100
public import P.M00377
public import P.M31855

@[expose] public section

namespace w387988

open w351061

theorem w033440 (hN : w685676) (hG : w557359) :
    w301850 :=
  hG _ hN

theorem w606252 (B : ℕ → ℕ → ℕ) (d : ℕ) : 0 < w033135 B d :=
  Nat.mul_pos d.succ_pos (Nat.succ_pos _)

theorem w918919 (hN : w685676) (hG : w557359)
    (hF : w160450) (hD : w165160) :
    w117209 := fun A C hA hC ↦
  hD _ w450511 (hF A C _ (w606252 _) w363945 hC
    (w033440 hN hG) hA)

theorem w461758 (hN : w685676) (hG : w557359)
    (hF : w160450) (hD : w001043) : w022188 :=
  fun A C hA hC ↦ hD _ (hF A C _ (w606252 _) w363945 hC
    (w033440 hN hG) hA)

end w387988
