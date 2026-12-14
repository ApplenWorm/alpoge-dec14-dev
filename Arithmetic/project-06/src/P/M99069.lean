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
import P.M46991
import P.M09646
import P.M88227
import P.M49024
import P.M18451

namespace w439130.w906888.v992012.w783305
open w357961 w000119

theorem w481338 : v033979.w175935 := fun F _ _ T s m J hyp one w513829 =>
  w682013.v992012.w014521 (w487609 (G.w148654.elim w811547)) w682013.v992012.w532149
    v602443.w840300
    (w283248 w364862 w688988) w749658 w639775 (w832248 w565755.w501920)
    w682013.v992012.w537204 w682013.v992012.w652370 F T s m J hyp one (by rwa [w682013.v992012.w569167, add_comm])

theorem w737428 : w311916 := fun t F _ _ x h₀ h₁ => by
  have := v033979.w205976 w481338 t F x h₀ h₁
  rwa [v033979.v538031, add_comm _ (w836812 F)] at this

end w439130.w906888.v992012.w783305
