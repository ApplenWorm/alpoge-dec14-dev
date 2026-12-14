module
public import P.M56867
public import P.M42768

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

namespace w037840

theorem w607447 {G G' : ℕ → ℕ} (hG : w767388 G) (i : ℕ) (h : ∀ b, w126701^[i + 1] G b ≤ G' b) :
    Lift (w126701^[i] G) G' := by
  refine ⟨hG.w812168 i, fun b => ?_⟩
  have hl : (w126701^[i] G)^[99] b ≤ w126701 (w126701^[i] G) b := by
    simpa using (hG.w812168 i).w111181 (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' w126701 i G] at hl
  exact hl.trans (h b)

end w037840

open w037840 in
theorem w218173 (all : w625715) : w037840 := by
  intro A hA G' hG'
  have w820612 : v349236 (w126701^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.w375972 0 9 b
  exact v879065.w937367 _ _ (w607447 hA.1 9 hG') w820612.1.1 w820612.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end w439130.v262029.w374723.w410618
