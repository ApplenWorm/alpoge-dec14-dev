import P.M54950
import P.M41081
import P.M80197

open scoped NNReal
noncomputable section
namespace w439130.E.w969710
open w357961 w357961.w080701 w903466 w357961.w080701.w551233

namespace v398553
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} {η l : ℝ}

theorem v791119 (h : w478944 p η l) (L : w057328 D η l) (j : ℕ) :
    Le ((L.G j).up (j + 1)) (L.G (j + 1)) ∧ w762319 (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) ∧
      Le (fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E := by
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hb := w787681.Lift.box (O := O) h hG hG' (O.w823148 h hG)
  exact ⟨(O.w823148 h hG).mono h hG hG' le_rfl fun _ _ => zero_le, hb.w228972,
    hb.mono h hG hb le_rfl fun _ _ => le_rfl⟩

end v398553

theorem w154976 : v398553 := by
  intro p _ _ w103826 n j η l S h ⟨D, L, hL⟩ hj
  have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
  obtain ⟨le, w228972, flat⟩ := v398553.v791119 h L j
  have key : (L.G j).up n = ((L.G j).up (j + 1)).up n := (w204390 j.le_succ hj' (L.G j)).symm
  rw [hL j, hL (j + 1), key]
  refine ⟨w968797 hj' le, ?_, ?_⟩
  · exact w990687 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' w228972
  · exact w968797 (x := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E)
      (y := fun E => L.G (j + 1) E ⊞₂ (L.G j).up (j + 1) E) hj' flat

end w439130.E.w969710
