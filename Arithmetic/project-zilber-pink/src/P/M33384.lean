module

public import P.M17602

@[expose] public section

open scoped NNReal
noncomputable section
namespace w357961.w560912.w880964
open w903466
variable {L : Type*} [w694147 L] {n n' m m' x z : w560912 L} (h : w880964 n n')
include h

theorem w362796 : w225675 n' = w225675 n := (w098175 h).1
theorem v477196 (hz : w746031 n n' z) : w478944 n n' z := h.w083920.1 hz
theorem w943628 (hz : 0 ≤ w530770 z n + w530770 z n') : w746031 n n' z :=
  h.w083920.2 ((h.w572674 z).antisymm hz)
theorem w860340 (hz : w746031 n n' z) : w530770 z n' = -w530770 z n :=
  eq_neg_of_add_eq_zero_right (h.v477196 hz)
theorem w388871 (hx : w746031 n n' x) (hz : w746031 n n' z) (t : ℝ≥0) :
    w530770 z (x ⊞₂ t • n) = w530770 z x + t * w530770 z n := by
  rw [(h.smul t).w828581 (h.w305559 hx t) (h.w305559 hz t), w659468]
theorem box (hm : w880964 m m') (h₁ : w746031 n n' m) (h₂ : w746031 n n' m') : w880964 (m ⊞₂ n) (m' ⊞₂ n') :=
  (w710409 h hm (h.v477196 h₁) (h.v477196 h₂)).1
theorem w271414 (hm : w880964 m m') (h₁ : w746031 n n' m) (h₂ : w746031 n n' m') (hz : w746031 n n' z)
    (hz' : w746031 m m' z) : w746031 (m ⊞₂ n) (m' ⊞₂ n') z :=
  (h.box hm h₁ h₂).w083920.2 ((w710409 h hm (h.v477196 h₁) (h.v477196 h₂)).2 z (h.v477196 hz)
    (hm.v477196 hz'))
end w357961.w560912.w880964
