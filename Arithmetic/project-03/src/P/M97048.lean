import P.M16422
import P.M43828

noncomputable section

namespace w439130.v447140.v204334

open w439130.v447140.v804606 Polynomial

theorem w616125 : w572932 := by
  intro s β Q hβ w814361 hQ
  exact w634522 ℂ (∑ i, ((Q i).natDegree + 1)) s β Q hβ w814361 le_rfl
    fun k _ => hQ k

end w439130.v447140.v204334
