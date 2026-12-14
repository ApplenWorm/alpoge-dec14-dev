module
public import P.M07793

@[expose] public section

noncomputable section

namespace w439130.w165611

namespace w232638

variable {F : Type} [Field F] {δ : ℕ}

theorem w920189 {f g : w247009 F δ} {M : GL (Fin 2) F} (h : f.v089376 g M) (x : Fin 2 → F) (n : ℕ) :
    g.lift^[n] ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) = (M : Matrix (Fin 2) (Fin 2) F).mulVec (f.lift^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, h]

theorem w391722 (A : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F) :
    v095923 (A.mulVec u) (A.mulVec v) = A.det * v095923 u v := by
  simp only [v095923, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

theorem w498950 (M : GL (Fin 2) F) (x : Fin 2 → F) :
    (M : Matrix (Fin 2) (Fin 2) F).mulVec x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have := congrArg (((M⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).mulVec) hx
    rwa [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  · rintro rfl
    exact Matrix.mulVec_zero _

theorem v121621 (M : GL (Fin 2) F) : (M : Matrix (Fin 2) (Fin 2) F).det ≠ 0 :=
  (Matrix.isUnit_det_of_invertible _).ne_zero

end w232638

open w232638 in
theorem w305554 : w232638 := by
  intro F _ δ f g M h x
  unfold w247009.w504043
  simp only [w920189 h, w391722, mul_eq_zero, v121621 M, false_or, ne_eq,
    w498950]

end w439130.w165611
