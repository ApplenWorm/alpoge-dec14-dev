import P.M51732
import P.M53374

open w439130.v850939.v567216

theorem w439130.v850939.v567216.w772677 {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    w049030 (2 ^ 2 ^ l) ∧ w935489 (2 ^ 2 ^ l) :=
  w838514 hk hl

theorem w436976 : w049030 (2 ^ 2 ^ 161) :=
  (w772677 (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem w266166 : w935489 (2 ^ 2 ^ 161) :=
  (w772677 (k := 150) (l := 161) (by norm_num) (by norm_num)).2
