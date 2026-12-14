import P.M96122
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

private theorem w099725 (n : ℕ) (r : Fin (n + 1)) (j : Fin n) :
    w865166 (K := K) n r j = 0 ∨ w865166 (K := K) n r j = 1 := by
  unfold w865166
  split_ifs <;> simp

omit [NumberField K] in
private theorem w617728 (w : InfinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : w467041 w (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold w467041
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => w ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem w611941 (v : FinitePlace K) {m : ℕ} (y : Fin m → K)
    (hy : ∀ j, y j = 0 ∨ y j = 1) : w369295 v (Fin.cons 1 y : Fin (m + 1) → K) = 1 := by
  unfold w369295
  refine le_antisymm (ciSup_le fun i => ?_)
    (Finite.le_ciSup_of_le (f := fun i => v ((Fin.cons 1 y : Fin (m + 1) → K) i)) 0 (by simp))
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · rcases hy k with h | h <;> simp [h]

private theorem w595727 (n : ℕ) (r : Fin (n + 1)) : w819823 (w865166 (K := K) n r) = 0 := by
  unfold w819823 v818239 w126728
  simp [w617728 _ _ (w099725 (K := K) n r),
    w611941 _ _ (w099725 (K := K) n r)]

theorem w650896 : w602839 := by
  intro K _ _ n
  have h : w224273 (w865166 (K := K) n) = 0 := by
    unfold w224273
    simp [w595727]
  unfold w767044
  rw [h, add_zero]

end w403962.w560503
