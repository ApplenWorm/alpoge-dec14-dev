module
public import P.M34928
public import P.M09392
public import P.M80056
public import P.M92582
public import P.M93650

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

namespace w695829

private theorem w050212 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) :
    (w126701^[3] G)^[99] b ≤ w126701^[8] G b := by
  have h := (hG.w812168 3).w111181 (i := 1) (by norm_num) b
  rw [pow_one, ← Function.iterate_succ_apply' w126701 3 G] at h
  exact h.trans (hG.w375972 4 4 b)

end w695829

theorem w998174 (size : w713627) : w695829 := by
  intro G hG w560534 G' hG'
  exact Field.w390934 w439130.V.w850248.w130639 Field.w013826 Field.w615318 (w126701^[3] G) G'
    ⟨hG.w812168 3, fun b => (w695829.w050212 hG b).trans (hG' b)⟩
    (size G hG w560534 _ fun _ => le_rfl)

end w439130.v262029.w374723.w410618
