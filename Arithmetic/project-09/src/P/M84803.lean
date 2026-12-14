module
public import P.M34928
public import P.M01699
public import P.M37274
public import P.M90854
public import P.M10165
public import P.M59062
public import P.M35996

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.v992012.w451509

namespace w069801

theorem w607447 {G H : ℕ → ℕ} (hG : w767388 G) (j : ℕ) (hH : ∀ b, w126701^[j + 1] G b ≤ H b) :
    Lift (w126701^[j] G) H := by
  refine ⟨hG.w812168 j, fun b => ?_⟩
  have h := (hG.w812168 j).w111181 (i := 1) (by norm_num) b
  rw [pow_one] at h
  rw [Function.iterate_succ_apply'] at hH
  exact h.trans (hH b)

end w069801

open w069801 in
theorem w701060 (size : w713627) (all : w702270) : w069801 := by
  intro G hG hC G' hG'
  have w024290 : v074912.v602443 (w126701^[5] G) := size G hG hC _ fun b => hG.w375972 3 2 b
  have w189463 : v074912.v602443 (w126701^[6] G) := size G hG hC _ fun b => hG.w375972 3 3 b
  have point : Field.w659887 (w126701^[6] G) := Field.w164784 _ _ (w607447 hG 5 fun _ => le_rfl) w024290
  have quot : w332159 (w126701^[5] G) := w140429 _ _ (w607447 hG 4 fun _ => le_rfl)
  have root : w805659.w210951 (w126701^[6] G) := w632517 _ _ (w607447 hG 5 fun _ => le_rfl) quot
  have sections : w805659.w797880 (w126701^[7] G) :=
    w029522 _ _ (w607447 hG 6 fun _ => le_rfl) w189463 point root
  have w342749 : w368785 (w126701^[7] G) (w300917 (w126701^[7] G)) := (all G hG hC _ fun _ => le_rfl).2.2.2.2.2
  exact w775478 _ _ (w607447 hG 7 hG') sections w342749

end w439130.v262029.w374723.w410618
