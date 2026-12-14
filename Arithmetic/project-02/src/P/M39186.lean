module
public import P.M34928
public import P.M89736
public import P.M84519
public import P.M59062

@[expose] public section

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655

namespace w589681

theorem w708740 {G : ℕ → ℕ} (hG : w767388 G) (i : ℕ) : Lift (w126701^[i] G) (w126701^[i + 1] G) := by
  refine ⟨hG.w812168 i, fun b => ?_⟩
  have h : (w126701^[i] G)^[99] b ≤ w126701 (w126701^[i] G) b := by
    simpa using (hG.w812168 i).w111181 (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' w126701 i G]
  exact h

theorem w607447 {G G' : ℕ → ℕ} (hG : w767388 G) (i : ℕ) (h : ∀ b, w126701^[i + 1] G b ≤ G' b) :
    Lift (w126701^[i] G) G' :=
  ⟨hG.w812168 i, fun b => ((w708740 hG i).2 b).trans (h b)⟩

end w589681

open w589681 in
theorem w334531 (size : w713627) (all : w702270) : w589681 := by
  intro G hG hC G' hG'
  have hS : ∀ i, v074912.v602443 (w126701^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.w375972 3 i b
  have hQ : w332159 (w126701^[6] G) := w140429 _ _ (w708740 hG 5)
  have hR : Field.w632519 (w126701^[7] G) :=
    Field.w144316 _ _ (w708740 hG 6) (hS 3) hQ
  exact w798481.w226809 _ _ (w607447 hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end w439130.v262029.w374723.w410618
