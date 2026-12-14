import P.M90629
import P.M43019

noncomputable section

namespace w439130.w633140

open w439130.V.w052580

theorem w952549 : w961128 := by
  intro w003287 w086351 w157548 L K _ _ _ _ X n b q w hn hX hw
  refine w086351 L K n (X.w667821 b) (w003287 L K X n hn hX b) q w fun p hpq hp => ?_
  obtain ⟨O, hO, w140321⟩ := w157548 L K n (X.w667821 b) (w003287 L K X n hn hX b) hn p hp
  have h : w ∈ O := hw O p hO.2.1 hpq w140321
  rw [← w140321]
  exact h

end w439130.w633140
