module

public import P.M56250

@[expose] public section

noncomputable section
open Polynomial
open scoped BigOperators NumberField

namespace w920300.v493898.w704916.w681157

open w357961 w883580 w883580.Field w903466 w920300.v493898.w704916 w920300.v493898.w704916.w760403
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : v166225 L} {k : ℕ}

theorem w974873 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 0 1 = -g 0 1 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

theorem w705674 (g : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg : g.det = 1) : g⁻¹ 1 1 = g 0 0 := by
  rw [Matrix.inv_def, hg, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
  simp

def w128737 (E : h.w555175 k) (v : Fin k) : L × L :=
  (-algebraMap (𝓞 L) L (E.w858857 v 0 1), algebraMap (𝓞 L) L (E.w858857 v 0 0))

theorem w677576 (E : h.w555175 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (w779527 k 1)) :
    (toF (𝔽 := L) (v042171 E 1) * toF (𝔽 := L) (w128421 E 1)) (v, i) m =
      w009707 (w304344 E ^ ((w779527 k 1 - 1 - m) / k) * X ^ (m : ℕ)) (w779527 k 1 - 1) (w128737 E v) := by
  have hk : w779527 k 1 - 1 + 1 = w779527 k 1 := by have := m.isLt; omega
  rw [toF, toF, ← (Matrix.map_mul (f := algebraMap (𝓞 L) L)), Matrix.map_apply, Matrix.mul_apply, w009707, hk,
    ← Fin.sum_univ_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_mul, v042171, w128421, hi, coeff_zero_eq_eval_zero]
  simp only [eval_mul, eval_pow, w904492.w881701, eval_add, eval_C, eval_X, mul_zero, zero_add]
  rw [w974873 _ (E.one v), w705674 _ (E.one v)]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [w128737, map_mul, map_pow, map_neg, hcoe]
  ring

theorem w023346 (E : h.w555175 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (w779527 k 1))
    (hm : (m : ℕ) < k) : (toF (𝔽 := L) (v042171 E 1) * toF (𝔽 := L) (w128421 E 1)) (v, i) m = 0 := by
  rw [w677576 E v i hi m]
  have hj : (w779527 k 1 - 1 - m) / k = 1 :=
    Nat.div_eq_of_lt_le (by simp only [w779527]; omega) (by simp only [w779527]; omega)
  have e : w779527 k 1 - 1 = (Finset.univ : Finset (Fin k)).card + (w779527 k 1 - 1 - k) := by
    simp only [Finset.card_univ, Fintype.card_fin, w779527]; omega
  have hd : (X ^ (m : ℕ) : (𝓞 L)[X]).natDegree ≤ w779527 k 1 - 1 - k :=
    (natDegree_X_pow_le _).trans (by simp only [w779527]; omega)
  rw [hj, pow_one, e, show w304344 E = ∏ w, (C (E.w858857 w 0 0) * X + C (E.w858857 w 0 1)) from rfl,
    w007486 _ _ _ _ _ hd]
  rw [Finset.prod_eq_zero (Finset.mem_univ v), zero_mul]
  have hcoe : ∀ x : 𝓞 L, ((x : 𝓞 L) : L) = algebraMap (𝓞 L) L x := fun _ => rfl
  simp only [w128737, hcoe]
  ring

theorem w175578 (E : h.w555175 k) (v : Fin k) (i : Fin (2 * 1)) (hi : (i : ℕ) = 0) (m : Fin (w779527 k 1))
    (hm : k ≤ (m : ℕ)) : (toF (𝔽 := L) (v042171 E 1) * toF (𝔽 := L) (w128421 E 1)) (v, i) m =
      (w128737 E v).1 ^ (m : ℕ) * (w128737 E v).2 ^ (w779527 k 1 - 1 - m) := by
  rw [w677576 E v i hi m]
  have w930122 := m.isLt
  have hj : (w779527 k 1 - 1 - m) / k = 0 := Nat.div_eq_of_lt (by simp only [w779527] at *; omega)
  rw [hj, pow_zero, one_mul, w055864 _ _ (by omega)]

theorem w255224 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (x : Fin (w779527 k 1) → h.W.M.W)
    (hx : ∀ v, ∑ m : Fin (w779527 k 1), (if (m : ℕ) < k then (0 : L) else
      (w128737 E v).1 ^ (m : ℕ) * (w128737 E v).2 ^ (w779527 k 1 - 1 - m)) • x m = 0)
    (m : Fin (w779527 k 1)) (hm : k ≤ (m : ℕ)) : x m = 0 := by
  classical
  have w930122 : (m : ℕ) < 2 * k := by have := m.isLt; simpa [w779527] using this
  have hc : ∀ v, algebraMap (𝓞 L) L (E.w858857 v 0 1) ≠ 0 := by
    intro v w573381
    apply h₀.2 v
    simp only [w904492.v999155.v957874, E.cast v, toF, Matrix.map_apply, w573381, mul_zero, zero_add, mul_one]
  have hb : ∀ v, (w128737 E v).1 ≠ 0 := fun v => neg_ne_zero.2 (hc v)
  have hinj : Function.Injective fun v => (w128737 E v).2 / (w128737 E v).1 := by
    intro v w hvw
    by_contra w713276
    apply E.w560302 w713276
    simp only at hvw
    rw [div_eq_div_iff (hb v) (hb w)] at hvw
    simp only [w128737] at hvw
    simp only [E.cast v, E.cast w, toF, Matrix.map_apply]
    linear_combination -hvw
  rw [← Module.forall_dual_apply_eq_zero_iff L (x m)]
  intro φ
  set N := w779527 k 1 - 1 with hN
  let Q : L[X] := ∑ m' : Fin (w779527 k 1), C (if (m' : ℕ) < k then 0 else φ (x m')) * X ^ (N - m')
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q hinj (fun v => ?_) ?_
    · have w573381 := congrArg φ (hx v)
      rw [map_sum, map_zero] at w573381
      simp only [map_smul, smul_eq_mul] at w573381
      have w369194 : (w128737 E v).1 ^ N ≠ 0 := pow_ne_zero _ (hb v)
      refine (mul_eq_zero.1 ?_).resolve_left w369194
      rw [eval_finset_sum, Finset.mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun m' _ => ?_) w573381
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      split_ifs with h1
      · simp
      · obtain ⟨j, hj⟩ : ∃ j, N = m' + j := ⟨N - m', by have := m'.isLt; simp only [hN, w779527] at *; omega⟩
        have hbv := hb v
        rw [hj, Nat.add_sub_cancel_left, pow_add, div_pow]
        field_simp
    · rw [Fintype.card_fin]
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := k - 1) fun m' _ => ?_) (by omega)
      split_ifs with h1
      · simp
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by have := m'.isLt; simp only [hN, w779527] at *; omega)
  have w639332 : Q.coeff (N - m) = φ (x m) := by
    simp only [Q, finset_sum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m]
    · rw [if_pos rfl, if_neg (not_lt.2 hm)]
    · intro m' _ w713276
      rw [if_neg]
      intro heq
      apply w713276
      ext
      have := m'.isLt
      simp only [hN, w779527] at *
      omega
    · simp
  rw [← w639332, hQ, coeff_zero]

end w920300.v493898.w704916.w681157
