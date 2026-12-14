import P.M86123
import P.M00169
import P.M04963
import P.M35315
import P.M74499
import P.M56765
import P.M06157
import P.M85002
import P.M29792
import P.M23522

namespace w439130.w873140

variable (w622782 : w779380 w885786) (lifts : E.w969710.w734085)
include w622782 lifts

theorem w586686 : w564828.w877623 v285448 (w761092 w257939) :=
  w269760 w846084.w550384 @w622782 w763049 w403962.w895625.w244005 w403962.w089526.w213371
    (w177196 w724269 (w213048 @lifts))

theorem w053171
    (w570589 : ∀ B, w564828.w877623 v285448 B → ∀ j, 2 ≤ j → w564828.w252312 j (w564828.w710886 B j))
    (size : w564828.w771819) (nat : w564828.w590723) (h : w564828.w925023) :
    w351061.w773498 ∧ w351061.w704086 :=
  have above := w570589 _ (w586686 @w622782 @lifts)
  ⟨w070138 above (w410714 size w086910) nat, fun a b c ha hb hab e hc hl => by
    simpa using w489035 above (w410714 size w086910) h a b c ha hb hab e hc (by simpa using hl)⟩

theorem w330295 (w719260 : w349787) : w351061.w523620 := fun d t F _ _ hF x h0 h1 =>
  (w262421 (w286904.w818685 w846084.elim) (w586686 @w622782 @lifts) d t F hF x h0
    h1).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (w719260 d t))
      (zero_le_one.trans (w403962.w604207 F))))

end w439130.w873140
