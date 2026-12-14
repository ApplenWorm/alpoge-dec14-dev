module
public import P.M41487
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w387988.w206840

private theorem w726273 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun p : ℕ × ℕ => G^[p.1] p.2 := by
  refine (Computable.nat_rec (g := Prod.snd) (h := fun _ q => G q.2) Computable.fst
    Computable.snd (hG.comp (Computable.snd.comp Computable.snd)).to₂).of_eq fun ⟨n, b⟩ => ?_
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg G ih).trans (Function.iterate_succ_apply' G n b).symm

theorem w702032 : w975052 := by
  intro G hG
  have hI := w726273 hG
  exact ⟨fun k => hI.comp ((Computable.const _).pair Computable.id),
    hI.comp ((hI.comp ((Computable.const 99).pair Computable.id)).pair Computable.id)⟩

end w387988.w206840
