module
public import P.M46889
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w166840

def w634267 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ := w140787 (R := ℝ) r v * w056814 r v

def v099498 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ :=
  fun k l => (w634267 r v)⁻¹ (Fin.castLE h k) (Fin.castLE h l)

theorem w332081 (r : ℕ) (v : Fin 3) : Matrix.BlockTriangular (w634267 r v) OrderDual.toDual :=
  fun _ _ hij => w002446 r v (OrderDual.toDual_lt_toDual.1 hij)

theorem w038750 (r : ℕ) (v : Fin 3) : IsUnit (w634267 r v).det := by
  rw [Matrix.det_of_isLowerTriangular _ (w332081 r v)]
  refine IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ => ?_)
  rw [show w634267 r v l l = sd r v l from w957155 r v l]
  exact (lt_of_lt_of_le (by positivity) (w284641 r v l)).ne'

theorem w116924 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) {k l : Fin (i + 1)} (w794563 : k < l) :
    v099498 r v h k l = 0 := by
  have w420806 := w332081 r v
  haveI := (w634267 r v).invertibleOfIsUnitDet (w038750 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular w420806
  exact hinv (OrderDual.toDual_lt_toDual.2 ((Fin.castLE_lt_castLE_iff h).2 w794563))

theorem w839308 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (l : Fin (i + 1)) :
    v099498 r v h l l = 1 / sd r v (Fin.castLE h l) := by
  have w420806 := w332081 r v
  haveI := (w634267 r v).invertibleOfIsUnitDet (w038750 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular w420806
  set j := Fin.castLE h l
  have hmul : (w634267 r v)⁻¹ * w634267 r v = 1 := Matrix.nonsing_inv_mul _ (w038750 r v)
  have h1 := congrFun (congrFun hmul j) j
  rw [Matrix.mul_apply, Finset.sum_eq_single j, Matrix.one_apply_eq] at h1
  · have h2 : w634267 r v j j = sd r v j := w957155 r v j
    rw [h2] at h1
    exact eq_one_div_of_mul_eq_one_left h1
  · intro b _ hb
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [show w634267 r v b j = 0 from w002446 r v hlt, mul_zero]
    · rw [hinv (OrderDual.toDual_lt_toDual.2 hgt), zero_mul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem w360421 (r : ℕ) (v : Fin 3) {i : ℕ} (h : i + 1 ≤ r + 1) (y : Fin (r + 1) → ℝ)
    (k : Fin (i + 1)) :
    (v099498 r v h *ᵥ fun l => v996149 v y (Fin.castLE h l)) k = ((w056814 r v)⁻¹ *ᵥ y) (Fin.castLE h k) := by
  have w420806 := w332081 r v
  haveI := (w634267 r v).invertibleOfIsUnitDet (w038750 r v)
  have hinv := Matrix.blockTriangular_inv_of_blockTriangular w420806
  have w106705 : w056814 r v * (w056814 r v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (w646358 r v)
  have e : w634267 r v *ᵥ ((w056814 r v)⁻¹ *ᵥ y) = v996149 v y := by
    rw [Matrix.mulVec_mulVec, w634267, mul_assoc, w106705, mul_one]
    rfl
  have e2 : (w634267 r v)⁻¹ *ᵥ v996149 v y = (w056814 r v)⁻¹ *ᵥ y := by
    rw [← e, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (w038750 r v), Matrix.one_mulVec]
  rw [← e2]
  simp only [Matrix.mulVec, dotProduct, v099498]
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro j hj
    have hlt : Fin.castLE h k < j := by
      by_contra hc
      push_neg at hc
      have hj' : (j : ℕ) < i + 1 := by
        have := Fin.le_def.1 hc
        simp only [Fin.coe_castLE] at this
        omega
      exact hj ⟨⟨j, hj'⟩, Fin.ext rfl⟩
    rw [hinv (OrderDual.toDual_lt_toDual.2 hlt), zero_mul]
  · intro m
    rfl

theorem w264741 {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → ℤ) (l : Fin (r + 1)) :
    ((v996149 v Z l : ℤ) : ℝ) = v996149 v (fun j => (Z j : ℝ)) l := by
  simp only [v996149, Matrix.mulVec, dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases hnd : v253188 v with _ | t <;> simp [w140787, hnd, w070193]

end w920300.Filter.w166840
