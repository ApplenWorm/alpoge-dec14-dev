import P.M62387
import P.M94494
import P.M26213

namespace w439130.v298554

theorem w809887 : w731778 E.w816080.w261680 :=
  fun _ _ hT hτ hι hn => E.w816080.w223150 E.w816080.w652370 hT hτ hι hn

section
variable (hL : w035431) (hH : w192611) (hF : w456378) (hT : w980052)
include hL hH hF

theorem w586686 : w877623 v285448 w761092 := hH _ (hL _ w809887)

theorem w136662 (d t : ℕ) : w351061.w588642 d (1 / (t + 1)) (w636332 d t) :=
  hF _ (w586686 hL hH hF) d t

include hT

theorem w125822 (d t : ℕ) : w351061.w588642 d (1 / (t + 1)) (w636332 d t) ∧
    w636332 d t < w351061.w719260 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨w136662 hL hH hF d t, (hT d t).trans_le (E.w980052.w834081 3 (Nat.sub_le _ _))⟩

theorem w586801 (hN : w146145) (n : ℕ) :
    w351061.w481361 (1 / (n + 1)) (w351061.w719260 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (w136662 hL hH hF 1 n)
  rwa [e] at h

end

end w439130.v298554
