module
public import P.M34928
public import P.M35996
public import P.M59062
public import P.M94150

public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

namespace w866467

theorem w681728 {G : ℕ → ℕ} (hG : w767388 G) : Lift G (w126701^[7] G) := by
  refine ⟨hG, fun b => ?_⟩
  have h := hG.w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  exact h.trans (hG.w375972 1 6 b)

theorem w748418 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) :
    (w126701^[7] G)^[99] b ≤ w126701^[8] G b := by
  have h := (hG.w812168 7).w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rwa [Function.iterate_succ_apply' w126701 7 G]

end w866467

open w866467 in
theorem w594264 (all : w702270) : w866467 := by
  intro G hG hc G' hG'
  exact w798481.w800121 (w126701^[7] G) G'
    ⟨hG.w812168 7, fun b => (w748418 hG b).trans (hG' b)⟩
    (w140429 G _ (w681728 hG)) (all G hG hc _ fun _ => le_rfl).1

end w439130.v262029.w374723.w410618
