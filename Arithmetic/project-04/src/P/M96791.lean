import P.M32657
import P.M48928
set_option autoImplicit false

namespace w803620.w719281
open GT

theorem v387518 (sub : w803620.w456900) (add : w803620.w444992) : w803620.w720146 := by
  classical
  intro k L _ _ _ _ ι _ W h
  let _ := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, w909576 k (s.sup W : IntermediateField k L) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sup_empty]
      exact ⟨(v239460 _).2 IntermediateField.fg_bot, 0, Fin.elim0, Fin.elim0, 1, 1, w763032, Subsingleton.elim _ _, one_pos,
        one_ne_zero, fun O _ _ => ⟨1, Fin.elim0, by simp⟩, fun i => i.elim0⟩
    | insert i s _ ih =>
      rw [Finset.sup_insert]
      obtain ⟨_, _, j, f, a⟩ := v791119 (W i) (s.sup W) ((v239460 _).1 (h i).1) ((v239460 _).1 ih.1)
      exact add k (W i) _ (h i) (sub k (W i) _ _ j ih f a)
  rw [← Finset.sup_univ_eq_iSup]
  exact key _

end w803620.w719281
