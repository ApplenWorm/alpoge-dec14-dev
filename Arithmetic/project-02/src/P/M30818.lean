import P.M69025

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w009999 {R S J K : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype J] [DecidableEq J]
    [Fintype K] {φ : S} {v : J → S} {h : K → S} {N : Matrix J J R} {Q : J → K → R[X]}
    (hN : ∀ j, φ * v j = ∑ i, algebraMap R S (N j i) * v i + ∑ a, aeval φ (Q j a) * h a) (j : J) :
    ∃ q : K → R[X], aeval φ N.charpoly * v j = ∑ a, aeval φ (q a) * h a := by
  have h₁ : ∀ j, ∑ i, aeval φ (N.charmatrix j i) * v i = ∑ a, aeval φ (Q j a) * h a := fun j => by
    rw [← sub_eq_iff_eq_add'.2 (hN j)]
    simp [Matrix.charmatrix_apply, Matrix.diagonal_apply, sub_mul, Finset.sum_sub_distrib, apply_ite]
  have h₂ : ∀ i, ∑ l, N.charmatrix.adjugate j l * N.charmatrix l i = if j = i then N.charpoly else 0 := fun i => by
    rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, Matrix.charpoly]
    simp
  refine ⟨fun a => ∑ l, N.charmatrix.adjugate j l * Q l a, ?_⟩
  calc aeval φ N.charpoly * v j = ∑ i, aeval φ (∑ l, N.charmatrix.adjugate j l * N.charmatrix l i) * v i := by
        simp [h₂, apply_ite]
    _ = ∑ l, aeval φ (N.charmatrix.adjugate j l) * ∑ i, aeval φ (N.charmatrix l i) * v i := by
        simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by
        simp only [h₁, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm

theorem w318084 {S J K : Type} [CommRing S] [Fintype J] [DecidableEq J] [Fintype K]
    [DecidableEq K] {W : Matrix J J S} {P Q : Matrix J K S} {U : Matrix K J S} {M V : Matrix K K S}
    (h₁ : W * P = Q * M) (h₂ : U * P + V * M = 1) : M.det ∣ W.det := by
  have h : Matrix.fromBlocks W (-Q) U V * Matrix.fromBlocks 1 P 0 M = Matrix.fromBlocks W 0 U 1 := by
    simp [Matrix.fromBlocks_multiply, h₁, h₂]
  have := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul, mul_one] at this
  exact Dvd.intro_left _ this

end w439130.w705092.w742786
