import P.M77963
import P.M93026
import P.M43568

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace w399838.w276988
open w581521 K

theorem w379362 {D : w063846} {R : ℕ} (hs : w224615 D R) :
    w580425 (A 99 R) fun z : w295602 D.n ℝ => z ∈ w715738 D.L ∧ N.w456816 D z = N.w456816 D D.y₀ := by
  have := v783589.w175094.w975141 hs.1
  have : w387423 (w975141 hs.1) D 0 := ⟨hs⟩
  exact w402775 (w975141 hs.1) 99

theorem w492735 {F : ℕ → ℕ} (g : w265480 F) : w280036 (w733626 F) := fun D R b hs l => by
  have B : w524132 (A 99 R) := (w975141 hs.1).w774495 99
  have c : v811181 ℝ (w295602 D.n ℝ) ≤ A 99 R := by
    show Fintype.card (Fin D.n × Unit) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, mul_one]
    exact hs.2.1.1.trans (Function.id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) 99 R)
  obtain ⟨-, w⟩ := w577477 B c (w379362 hs) (x := D.y₀) ⟨D.mem, rfl⟩
  have fin : {z ∈ w715738 D.L | N.w456816 D z = N.w456816 D D.y₀}.Finite := w581521.R.w039743 D.mem
  have k := (w fin.countable).2
  have e : A 5 (A 99 R) = A 104 R := by unfold A; rw [← Function.iterate_add_apply]
  rw [e] at k
  exact k.trans ((K.w349825 g (n := 12) (by norm_num) R).trans ((J.w844177 g (by norm_num) R).trans l))

end w399838.w276988
