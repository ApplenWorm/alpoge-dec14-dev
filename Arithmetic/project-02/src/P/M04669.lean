import P.M59725

namespace w439130.w902588.v581810

open scoped Classical NNReal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] (X : Frame k F) {P : w877358 k F} {z : F}

noncomputable def w508061 (co : w186646) (hz : P.v121985 z = 1) (n i : ℤ) : F →ₗ[k] k where
  toFun := v325187 X n z P i
  map_add' f g := by simp only [v325187, add_div, (co k F X P z hz).1]
  map_smul' c f := by simp only [v325187, smul_div_assoc, (co k F X P z hz).2.1, RingHom.id_apply, smul_eq_mul]

theorem w399998 (co : w186646) (hz : P.v121985 z = 1) (n i : ℤ) (q : F) : w508061 X co hz n i q = v325187 X n z P i q := rfl

theorem w572447 (co : w186646) (hz : P.v121985 z = 1) (n i : ℤ) (q : F) :
    P.v494659 (i - n * X.K P) q ↔ ∀ l < i, v325187 X n z P l q = 0 :=
  ((co k F X P z hz).2.2.2.2.2.2.2.2.1 n i q).trans ((co k F X P z hz).2.2.2.2.1 _ _)

theorem w673854 (cl : w325526) (n : ℤ) {E E' : v211053 k F} (h : E ≤ E') : X.R n E ≤ X.R n E' :=
  w916034 cl.w335429 (add_le_add_right h _)

end w439130.w902588.v581810
