import P.M34315
import P.M54779
import P.M77392
import P.M52583

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.checkSynthOrder false
noncomputable section
namespace w399838.w930260.w891315
open w581521 Matrix w581521.w926680
open w581521.W (w921278)

theorem den {R m n : ℕ} (b : w399838.w524132 R) {s : Matrix (Fin m) (Fin n) ℚ} (h : (w943200 s).p R) : w921278 (A 2 R) s :=
  (W.v129527.den K.v783589.w085240 (w448644.1 h)).imp fun _ u => ⟨u.1, u.2.1.trans ((K.w294069 b _).trans (K.P.w214441 1 _)), u.2.2⟩
theorem w477217 {R : ℕ} (b : w399838.w524132 R) {D : w063846} (s : v721114 D.L R) {y v : w295602 D.n ℝ} (h : w436018 ℝ R y) (h' : w436018 ℝ R v) : w770535 D y v ≤ A 2 R := by
  have : K.w812906 (K.w407511 b) D.L 0 := ⟨s⟩
  have : K.w779472 ℝ (K.w407511 b) y 0 := ⟨h⟩
  have : K.w779472 ℝ (K.w407511 b) v 0 := ⟨h'⟩
  have a : w123946 (A 1 R) (w770535 D y v) := w060607.w758391 (K.v015092 (K := ℝ) (K.w407511 b) 99 (b := w770535 D y v) (by decide) ()) (K.w102175 b 99)
  have := (K.v783589.w085240 _ _ (K.w891315.w174985 Complex.ofRealHom a)).1
  rw [Complex.ofRealHom_eq_coe, Complex.norm_real] at this
  exact ((Real.le_norm_self _).trans this).trans (by exact_mod_cast lt_ack_right 6 (A 1 R))
variable [Sc]
theorem w129597 (D : w063846) (y : w295602 D.n ℝ) : w213904 ((w943200 D).v873474 (w920358 y)) 4 w943200 fun K : ℕ => ∀ i, w770535 D y (w729349 (w684624 (Pi.single i 1))) ≤ K :=
  .w095575 (j := 2) (let ⟨K, h⟩ := (Set.finite_range fun i => w770535 D y (w729349 (w684624 (Pi.single i 1)))).bddAbove
    (exists_nat_ge K).imp fun _ k i => (h ⟨i, rfl⟩).trans k) fun R b s => ⟨_, le_refl (A 2 R), fun i => w477217 b (w428210.1 s.1).2.1 (w822039.1 s.2)
      fun j => (Rat.cast_intCast (α := ℝ) _).symm.subst (motive := w123946 R) (w060607.w511838 (c := Pi.single (M := fun _ => ℤ) i 1 j.1) (by
        have := K.P.v224196 b (k := 1)
        rw [Pi.single_apply]; split_ifs <;> simp [this]) (K.P.v224196 b))⟩

end w399838.w930260.w891315
