import P.M06702

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w439130.w906888 w439130.w906888.w682013

namespace w436776
universe u

def w576240 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem w096361 (F : Type) [Field F] (e : ℕ) :
    w223589 F (w576240 e) * w837720 F (w788089 (Fin 1) (Fin e)) = w837720 F (w645948.w995356 e) := by
  ext k j
  simp [Matrix.mul_apply, w223589, w788089, w904492.w271316, w576240]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem w502635 (F : Type) [Field F] (e : ℕ) :
    (w837720 F (w788089 (Fin 1) (Fin e))).transpose * w837720 F (w788089 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, w788089, Matrix.one_apply, eq_comm]

theorem w791160 {R : Type} [CommRing R] {M : v747052.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) : (A.map t).v663963 t = A := by
  rw [v747052.Sub.v466605]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).v663963 t = (((⊥ : M.Sub κ).v663963 t).map t).map s := by
        rw [v747052.Sub.v708928, h, v747052.Sub.v117787]
    _ ≤ (⊥ : M.Sub κ).map s := v747052.Sub.v146988 s ((v747052.Sub.v144200 t).l_u_le ⊥)
    _ = ⊥ := v747052.Sub.v985778 s

theorem w641644 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤ 2 * w894435 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, w894435]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end w436776

open w436776 in
theorem w678200 : w436776 := by
  intro A e S hS
  have hY : A.B.tow058570.v968609 (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))) := v747052.v968609.map _ hS
  have hX : S.map (w837720 A.F (w645948.w995356 e)) =
      (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))).map (w223589 A.F (w576240 e)) := by
    rw [v747052.Sub.v708928, w096361]
  have cut := A.dg.cut _ hY
  rw [w791160 (w502635 A.F e)] at cut
  have left := A.dg.nonpos _ (v747052.v968609.map (w837720 A.F (w179921 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.v918804 (w179921 (Fin 1) (Fin e)) (S.map (w837720 A.F (w788089 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have card := w641644 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end w439130.w906888.v602443.w237942
