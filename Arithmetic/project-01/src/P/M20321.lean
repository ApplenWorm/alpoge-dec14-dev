import P.M55593

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021.v262492
open w357961 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w719639

variable (A : v166225)

private theorem w464003 {ι κ : Type} [Fintype ι] [DecidableEq κ] (e : ι ≃ κ) :
    w223589 A.F e * w223589 A.F e.symm = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm j) (fun k _ hk => by simp [w223589, Ne.symm hk])
    (by simp)]
  simp [w223589, Matrix.one_apply, eq_comm]

theorem w007381 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊥ : A.M.Sub ι) = A.dg.deg (⊥ : A.M.Sub κ) := by
  classical
  rw [← v747052.Sub.v985778 (w223589 A.F e), A.dg.reindex e ⊥ (v747052.v968609.bot ι)]

theorem w768397 {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) :
    A.dg.deg (⊤ : A.M.Sub ι) = A.dg.deg (⊤ : A.M.Sub κ) := by
  classical
  rw [← v747052.Sub.v554012 (w464003 A e), A.dg.reindex e ⊤ (v747052.v968609.top ι)]

theorem w118364 (ι : Type) [Fintype ι] :
    A.dg.deg (⊥ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊥ : A.M.Sub ι) := by
  rw [← v747052.Sub.w115546, A.dg.w530411 _ _ (v747052.v968609.bot ι) (v747052.v968609.bot Unit)]
  have unit : A.dg.deg (⊥ : A.M.Sub Unit) = 0 := A.w978364
  rw [unit, add_zero]

theorem w116205 (ι : Type) [Fintype ι] :
    A.dg.deg (⊤ : A.M.Sub (ι ⊕ Unit)) = A.dg.deg (⊤ : A.M.Sub ι) := by
  rw [← v747052.Sub.w898956, A.dg.w530411 _ _ (v747052.v968609.top ι) (v747052.v968609.top Unit)]
  have unit : A.dg.deg (⊤ : A.M.Sub Unit) = 0 := A.w379882
  rw [unit, add_zero]

theorem w475522 (n : ℕ) :
    A.dg.deg (⊥ : A.M.Sub (Fin n)) = 0 ∧ A.dg.deg (⊤ : A.M.Sub (Fin n)) = 0 := by
  induction n with
  | zero =>
    rw [← w118364, w007381 A (Equiv.emptySum (Fin 0) Unit), ← w116205,
      w768397 A (Equiv.emptySum (Fin 0) Unit)]
    exact ⟨A.w978364, A.w379882⟩
  | succ n ih =>
    let e := (Equiv.optionEquivSumPUnit (Fin n)).symm.trans (finSuccEquiv n).symm
    rw [← w007381 A e, w118364, ← w768397 A e, w116205]
    exact ih

end w719639

theorem w511907 : w719639 := fun A ι _ => by
  rw [w719639.w007381 A (Fintype.equivFin ι), w719639.w768397 A (Fintype.equivFin ι)]
  exact w719639.w475522 A _

end w439130.w906888.v602443.w514021.v262492
