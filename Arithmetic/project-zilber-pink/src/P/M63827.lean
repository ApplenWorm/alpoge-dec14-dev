import P.M77375
import P.M94200
import P.M06449
import P.M09462

set_option autoImplicit false
noncomputable section
namespace w399838.w814828.v129527
open Matrix w399838 w399838.w060607

theorem w317467 (R n : ℕ) (P : Matrix (Fin n) (Fin n) ℂ) (b : w524132 R) (c : n ≤ R) (h : ∀ i j, w123946 R (P i j)) :
    w123946 (A 9 R) P.det⁻¹ ∧ ∀ i j, w123946 (A 9 R) (P⁻¹ i j) := by
  have t : 2 ≤ R := le_trans (by norm_num) b
  have c' : Fintype.card (Fin n) ≤ R := by simpa using c
  have hd : w123946 (w857491^[12] R) P.det := w399838.K.w559729.w365017 t c' h
  have hadj : ∀ i j, w123946 (w857491^[12] R) (P.adjugate i j) := by
    intro i j
    rw [Matrix.adjugate_apply]
    refine w399838.K.w559729.w365017 t c' fun k l => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simpa using w511838 (K := ℂ) (c := 1) (R := R) (by norm_num; omega) (by omega)
      · simpa using w511838 (K := ℂ) (c := 0) (R := R) (by norm_num) (by omega)
    · exact h _ _
  have up : w857491^[16] R ≤ A 9 R := (w461592 b).trans (w894628 (by norm_num) R)
  have up' : w857491^[12] R ≤ A 9 R := (w761155 (by norm_num) R).trans up
  refine ⟨w399838.w060607.w758391 (w399838.K.w891315.w128281 hd) up', fun i j => ?_⟩
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  have m := w722621 (w399838.K.w891315.w128281 hd) (hadj i j) (t.trans (w180749 12 R))
  rw [← Function.iterate_add_apply] at m
  exact w399838.w060607.w758391 m up

theorem w728410 : w843061 := fun R n P b c h => w317467 R n P b c h

end w399838.w814828.v129527
