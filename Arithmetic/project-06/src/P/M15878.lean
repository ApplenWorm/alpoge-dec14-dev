import P.M18451
import P.M06860
import P.M21910
import P.M06156
import P.M74652
import P.M45002
import P.M50947

namespace w439130.w906888.v992012
open v033979 NumberField E.w980052
open w351061 (w719260)

def w999652 (k : ℕ) : ℕ := 2 ^ 2 ^ 2 ^ (4 * k + 160)
def w951712 : ℕ → ℕ → ℕ := w768112 w999652
def w982846 : ℕ → ℕ := w975576 w951712

open w042895.w547524 in
theorem w599858 : (Computable fun q : ℕ × ℕ => w951712 q.1 q.2) ∧ Computable w982846 :=
  have h : Computable w999652 := w889276 (.const 2) (w889276 (.const 2) (w889276 (.const 2)
    (w598181 (w914910 (.const 4) w677386) (.const 160))))
  ⟨w398155 h, w366074 h⟩

variable (slope : w175935)
include slope

theorem w368899 : w984917 w999652 := by
  intro F _ _ ι κ _ _ n s k J hι hκ hn hnk hs w513829
  have one : k ≤ 2 ^ (k + 20) := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have w641148 : 36 * (k + 20) + 460 ≤ 2 ^ (4 * k + 160) := by
    have := Nat.lt_two_pow_self (n := 4 * k)
    rw [pow_add]
    omega
  have factor : w589510 n k k ≤ w999652 k := v599322.w650241
    (w939578 (by omega) hn (hnk.trans one) one (v599322.w790401 one (by omega))) w641148
  have exponent : w397788 n ≤ w999652 k :=
    v599322.w790401 (y := 2 ^ (4 * k + 160)) (w740079 hn (hnk.trans one)) (by omega)
  refine w487073.w451509.w563477.w062378 (w979751 slope hn hnk F ι κ s k J hι hκ hs le_rfl ?_) factor
  exact (((w539082 _ F).2.1 _ _ factor).trans ((w857439 F).2.2.2.1 _ _ exponent)).trans w513829

theorem w577244 : w455397 w951712 :=
  w462699 (w368899 slope)

open w845435 in
theorem w896562 : w917941 w982846 :=
  w703744 (w368899 slope) w495891
    (w571678 w654141 w389273 (w542308 w389273) w495891 w374670) w146727
    v796865 w762389

theorem w133589 : w487073.w451509.w902747 fun g => ack 12 (g + 5) :=
  (v262029.w945044.w952326 (w368899 slope)).mono (w860806 fun j => by
    have h : 4 * j + 160 ≤ 2 ^ (j + 180) := by
      have := Nat.lt_two_pow_self (n := j)
      rw [pow_add]
      omega
    exact w834081 3 (h.trans (Nat.pow_le_pow_right two_pos (w742445 4 _))))

theorem w734621 : w984376 := (v262029.w945044.w176049 (w368899 slope)).1

end w439130.w906888.v992012
