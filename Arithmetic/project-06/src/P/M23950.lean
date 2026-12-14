import P.M27266
import P.M14770
import P.M83097
import P.M76813
import P.M14290
import P.M95494
import P.M03402
import P.M29496
import P.M14569
import P.M37283
import P.M43372
import P.M46991
import P.M15878
import P.M09646
import P.M88227
import P.M49024

namespace w439130.w906888.v992012
open w357961 w000119

theorem w481338 : v033979.w175935 := fun F _ _ T s m J hyp one w513829 =>
  w682013.v992012.w014521 (w487609 (G.w148654.elim w811547)) w682013.v992012.w532149
    v602443.w840300
    (w283248 w364862 w688988) w749658 w639775 (w832248 w565755.w501920)
    w682013.v992012.w537204 w682013.v992012.w652370 F T s m J hyp one (by rwa [w682013.v992012.w569167, add_comm])

theorem w737428 : w311916 := fun t F _ _ x h₀ h₁ => by
  have := v033979.w205976 w481338 t F x h₀ h₁
  rwa [v033979.v538031, add_comm _ (w836812 F)] at this

theorem w435192 : w213915 fun t => w351061.w719260 2 (2 ^ 16 * (t + 2)) := v033979.w006151 w481338

theorem w686635 : w366918 := fun t F _ _ x h₀ h₁ => by
  have lin : ∀ a : ℕ, 2 ^ 3 * (a * (t + 2)) ≤ 2 ^ (a * (t + 2)) ∨ a * (t + 2) < 6 := fun a => by
    generalize a * (t + 2) = y
    refine (Nat.lt_or_ge y 6).symm.imp_left fun h => ?_
    induction y, h using Nat.le_induction with
    | base => norm_num
    | succ y h ih => rw [pow_succ 2 y]; omega
  have C : w351061.w719260 2 (2 ^ 16 * (t + 2)) ≤ w351061.w719260 3 (2 ^ 13 * (t + 2)) :=
    E.w980052.w834081 2 (show _ ≤ 2 ^ (2 ^ 13 * (t + 2)) by have := lin (2 ^ 13); omega)
  have e : 2 ^ (2 ^ 13 * (t + 2)) ≤ w351061.w719260 2 (2 ^ 11 * (t + 2)) :=
    Nat.pow_le_pow_right two_pos (show _ ≤ 2 ^ (2 ^ 11 * (t + 2)) by have := lin (2 ^ 11); omega)
  have := (v033979.w205976 w481338 t F x h₀ h₁).trans (add_le_add le_rfl
    (((v033979.w539082 _ F).2.1 _ _ C).trans ((v033979.w539082 _ F).2.2.2.1 _ _ e)))
  rwa [v033979.v538031, add_comm _ (w836812 F)] at this

theorem w024765 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    v033979.w074723 q (1 / (t + 1)) (v033979.w397788 (v033979.w987364 q t)) (v033979.w035846 q t) :=
  v033979.w114651 w481338 hq t

theorem w007052 : w984917 w999652 := w368899 w481338

theorem w300277 : w455397 w951712 := w577244 w481338

theorem w489673 : w917941 w982846 := w896562 w481338

theorem w362183 : w487073.w451509.w902747 fun g => ack 12 (g + 5) := w133589 w481338

theorem w176049 : w984376 := w734621 w481338

end w439130.w906888.v992012
