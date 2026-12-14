module

public import P.M44989
public import P.M78089
public import P.M01150
public import P.M05498
public import P.M80787

@[expose] public section

noncomputable section

namespace w920300.w403676.w168150

open w357961 w357961.v746865 Matrix

variable {A : v746865} (d : v622112 A) {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w170733 {U : ι → A.M.Sub Unit} (hU : ∀ i, A.v968609 (U i)) (w : ι → ℚ)
    (hw : ∀ i, w i ≠ 0) :
    d.w921249 (w904492.w264436 U) (Matrix.diagonal w) = ∑ i, w322504.w553964 (M := A.M) (U i) * Real.log |(w i : ℝ)| := by
  classical
  set e : Unit × ι ≃ ι := Equiv.uniqueProd ι Unit with he
  set t : ι → Matrix Unit Unit ℚ := fun j => w j • (1 : Matrix Unit Unit ℚ) with ht
  have hdiag : Matrix.diagonal w = (Matrix.blockDiagonal t).submatrix e.symm e.symm := by
    ext i i'
    by_cases h : i = i'
    · subst h
      simp [he, ht, Matrix.blockDiagonal_apply]
    · simp [he, ht, Matrix.blockDiagonal_apply, Matrix.diagonal_apply_ne _ h, h]
  rw [v746865.w674267.w286086, hdiag, d.w135930 e e (v746865.w929122 hU) (Matrix.blockDiagonal t),
    w339620.w290115 d hU t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ht, d.w372065 (hU j) 1 (hw j), d.w092019 (hU j), v747052.Sub.v117787, zero_add]

end w920300.w403676.w168150
