import P.M87751
import P.M02356
import P.M09234

set_option autoImplicit false

namespace w056784.G
open w810138 w299695 w299695.G

theorem w406359 (p1 : w250134.w047994) : H.w776904 (w731930 20) :=
  w140361 p1 (w439130.v819083.w947448 w439130.w906888.w487073.w638647 _ w439130.v819083.w293031) fun Z w512847 => by
    have e : ∀ x, w351061.w719260 3 x = 2 ^ 2 ^ 2 ^ x := fun _ => rfl
    have hn := le_refl Z
    refine (?_ : Le 20 Z _) w512847
    beta_reduce
    rw [e]
    repeat' first | exact Le.v570375 (by with_reducible assumption) | (with_reducible first | apply Le.add | apply Le.mul | apply Le.pow | apply Le.v576702 | apply Le.max | apply Le.v121055 | apply w283915) | exact Le.v952775

theorem w956474 (h0 : w228282.w642562.v019152) : H.w457733 := fun g M l R f =>
  have hM : M ≤ R := (w633640 95 M).trans f.1
  (w184017.w241435 h0 (l.w744622.mono hM) f.2 l.1 hM (l.v177035 (N.w867942 _ g)
    (up (w873496 w503045 (v080436.w641148 g) (Nat.le_add_right _ _) (v764192 (v080436.w641148 g)))))).mono (up le_rfl)

theorem w786551 (h : w228282.w642562.w283121 7) : H.w763814 := fun g M l r 𝔲 D _ _ T hT k e => (h g M l r 𝔲 D).1 T hT k e

end w056784.G
