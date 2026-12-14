import P.M25515
import P.M12705
import P.M03005
import P.M84427
import P.M00914
import P.M85002
import P.M29792
import P.M61177
import P.M97658

namespace w439130.w564828

theorem w586686 : w877623 v285448 w761092 :=
  w213371 _ (w244005 w846084.w550384 _ (w763049 (v599322.w844262 v262029.v113175.w707270)))

theorem w997331 (w570589 : ∀ j, 2 ≤ j → w252312 j (w710886 w761092 j)) (size : w771819) (nat : w590723)
    (h : w925023) : w351061.w252386 ∧ w351061.w540338 :=
  ⟨w070138 w570589 (w410714 size) nat, fun a b c ha hb hab e hc hl => by
    simpa using w489035 w570589 (w410714 size) h a b c ha hb hab e hc (by simpa using hl)⟩

end w439130.w564828
