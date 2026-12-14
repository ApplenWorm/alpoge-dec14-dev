module
public import P.M71312
public import P.M30006
public import P.M06904
public import P.M47064
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter.w929171

open w920300.Filter

theorem w913499 (t : ℝ) (p : ℝ[X]) (r k : ℕ) (hp : p.natDegree ≤ r) :
    (taylor t p).coeff k =
      ∑ i ∈ Finset.range (r + 1), ((i.choose k : ℕ) : ℝ) * t ^ (i - k) * p.coeff i := by
  rw [taylor_coeff, hasseDeriv_apply,
    sum_over_range' p (f := fun i a => monomial (i - k) (((i.choose k : ℕ) : ℝ) * a))
      (fun n => by simp) (r + 1) (by omega), eval_finset_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial]
  ring

theorem w963096 (v : Fin 3) : (∃ t : ℤ, v253188 v = some t) ∨ v = 2 := by
  fin_cases v
  · exact Or.inl ⟨-1, rfl⟩
  · exact Or.inl ⟨-2, rfl⟩
  · exact Or.inr rfl

theorem w456052 (x β : ℝ) : (C x + C β * X).natDegree ≤ 1 := by
  rw [add_comm]
  exact natDegree_linear_le

theorem w926159 (v : Fin 3) : (v514491 v).natDegree ≤ 1 := by
  rcases w963096 v with ⟨t, h⟩ | rfl
  · simp only [v514491, h]
    exact w456052 _ _
  · rw [w674175.w054488]
    exact w456052 _ _

theorem w614163 (v : Fin 3) : (v056575 v).natDegree ≤ 1 := by
  rcases w963096 v with ⟨t, h⟩ | rfl
  · simp only [v056575, h]
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  · rw [w674175.w806910, natDegree_C]
    exact zero_le_one

theorem w751434 (r : ℕ) (v : Fin 3) (l : ℕ) (hl : l ≤ r) :
    (w086327.v345744 r v l).natDegree ≤ r := by
  unfold w086327.v345744
  have h1 := natDegree_pow_le_of_le (r - l) (w926159 v)
  have h2 := natDegree_pow_le_of_le l (w614163 v)
  have h3 := natDegree_C_mul_le (Real.sqrt ((r.choose l : ℕ) : ℝ)) (v514491 v ^ (r - l))
  have h4 := natDegree_mul_le (p := C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * v514491 v ^ (r - l))
    (q := v056575 v ^ l)
  omega

theorem w245484 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) :
    taylor (t : ℝ) (v514491 v) = C (la v) + C ((w416749 + w302917 * t) / la v) * X := by
  have hl := w674175.w662414 v
  have hsq : la v * la v = w439279 t t := by
    rw [← sq, w674175.w461367, w674175.w714864 h]
  have e : (w181017 + w416749 * t) / la v + (w416749 + w302917 * t) / la v * t = la v := by
    rw [div_mul_eq_mul_div, ← add_div, div_eq_iff hl.ne', hsq]
    simp only [w439279]
    ring
  simp only [v514491, h, map_add, taylor_C, taylor_mul, taylor_X]
  set p := (w181017 + w416749 * (t : ℝ)) / la v
  set q := (w416749 + w302917 * (t : ℝ)) / la v
  rw [← e, map_add, map_mul]
  ring

theorem w639192 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) :
    taylor (t : ℝ) (v056575 v) = C (Real.sqrt det / la v) * X := by
  simp only [v056575, h, taylor_mul, taylor_C, map_sub, taylor_X]
  ring

theorem w403379 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) (r l : ℕ) :
    taylor (t : ℝ) (w086327.v345744 r v l) = C (Real.sqrt ((r.choose l : ℕ) : ℝ)) *
      (C (la v) + C ((w416749 + w302917 * t) / la v) * X) ^ (r - l) *
        (C (Real.sqrt det / la v) * X) ^ l := by
  rw [w086327.v345744, taylor_mul, taylor_mul, taylor_C, taylor_pow, taylor_pow, w245484 h,
    w639192 h]

theorem w266464 (a x β c : ℝ) (m l k : ℕ) :
    (C a * (C x + C β * X) ^ m * (C c * X) ^ l).coeff k =
      if l ≤ k then (C a * (C x + C β * X) ^ m * C (c ^ l)).coeff (k - l) else 0 := by
  rw [mul_pow, ← C_pow, ← mul_assoc, coeff_mul_X_pow']

theorem w612343 (x β : ℝ) (m : ℕ) : ((C x + C β * X) ^ m).coeff m = β ^ m := by
  have h := coeff_pow_of_natDegree_le (m := m) (w456052 x β)
  rw [mul_one] at h
  rw [h]
  simp

theorem w672327 (x β : ℝ) (m n : ℕ) (h : m < n) : ((C x + C β * X) ^ m).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt
    (lt_of_le_of_lt ((natDegree_pow_le_of_le m (w456052 x β)).trans (mul_one m).le) h)

theorem w604562 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) (r : ℕ) (k l : Fin (r + 1)) :
    (w140787 (R := ℝ) r v * w056814 r v) k l = (taylor (t : ℝ) (w086327.v345744 r v l)).coeff k := by
  rw [w913499 _ _ r _ (w751434 r v l (Nat.lt_succ_iff.mp l.isLt))]
  refine Eq.trans ?_ (Fin.sum_univ_eq_sum_range (fun i => ((i.choose k : ℕ) : ℝ) * (t : ℝ) ^ (i - k) *
    (w086327.v345744 r v l).coeff i) (r + 1))
  simp only [Matrix.mul_apply, w140787, h, w070193, w086327.w047705]
  all_goals rfl

theorem w008059 (r : ℕ) (k l : Fin (r + 1)) :
    (w140787 (R := ℝ) r 2 * w056814 r 2) k l = (w086327.v345744 r 2 l).coeff (r - k) := by
  have h2 : v253188 2 = none := rfl
  rw [Matrix.mul_apply]
  simp only [w140787, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, w086327.w047705, Fin.val_rev]
  congr 1
  omega

theorem w915297 (r l n : ℕ) :
    (w086327.v345744 r 2 l).coeff n = Real.sqrt ((r.choose l : ℕ) : ℝ) *
      ((C (w416749 / la 2) + C (w302917 / la 2) * X) ^ (r - l)).coeff n * (Real.sqrt det / la 2) ^ l := by
  rw [w086327.v345744, w674175.w054488, w674175.w806910, ← C_pow, coeff_mul_C, coeff_C_mul]

theorem w044059 : w302917 / la 2 = la 2 := by
  rw [div_eq_iff (w674175.w662414 2).ne', ← sq, w674175.w461367, w674175.w378141]

theorem w961581 (v : Fin 3) : (1 / 3 : ℝ) ≤ la v := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3), la]
  apply Real.sqrt_le_sqrt
  fin_cases v <;> norm_num [v599770, A]

theorem w137518 (v : Fin 3) : (1 / 3 : ℝ) ≤ Real.sqrt det / la v := by
  have hla := w674175.w662414 v
  rw [le_div_iff₀ hla, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / 3 * la v)]
  apply Real.sqrt_le_sqrt
  rw [mul_pow, w674175.w461367, w674175.w481183]
  fin_cases v <;> norm_num [v599770, A]

theorem w503670 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (w z : Fin n → ℝ) :
    ∑ l, w l * (Mᵀ *ᵥ z) l ^ 2 = z ⬝ᵥ ((M * Matrix.diagonal w * Mᵀ) *ᵥ z) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem w704594 {n : ℕ} (c : Fin 3 → ℝ) (Y : Fin 3 → Matrix (Fin n) (Fin n) ℝ) (z : Fin n → ℝ) :
    ∑ v, c v * (z ⬝ᵥ (Y v *ᵥ z)) = z ⬝ᵥ ((∑ v, c v • Y v) *ᵥ z) := by
  simp only [Fin.sum_univ_three, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]

end w920300.Filter.w929171

namespace w920300.Filter

theorem v232785 : det = ∏ v, A v := w674175.v232785

theorem w714864 {v : Fin 3} {t : ℤ} (h : v253188 v = some t) : w439279 t t = v599770 v * A v :=
  w674175.w714864 h

theorem w378141 : w302917 = v599770 2 * A 2 := w674175.w378141

theorem w461367 (v : Fin 3) : la v ^ 2 = v599770 v * A v := w674175.w461367 v

theorem w123885 (v : Fin 3) (σ τ : ℝ) :
    w439279 σ τ = (v514491 v).eval σ * (v514491 v).eval τ + (v056575 v).eval σ * (v056575 v).eval τ :=
  w674175.w123885 v σ τ

theorem w473052 (σ τ : ℝ) : ∑ v, v599770 v * ((v514491 v).eval σ * (v514491 v).eval τ) = w439279 σ τ :=
  w674175.w473052 σ τ

theorem w598965 (r : ℕ) (v : Fin 3) : w056814 r v * (w056814 r v)ᵀ = w305943 r :=
  w086327.w598965 r v

theorem w172460 (r : ℕ) :
    ∑ v, v599770 v • (w056814 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
      (w056814 r v)ᵀ) = (r : ℝ) • w305943 r :=
  w086327.w172460 r

theorem w002446 (r : ℕ) (v : Fin 3) {k l : Fin (r + 1)} (h : k < l) :
    (w140787 (R := ℝ) r v * w056814 r v) k l = 0 := by
  have w794563 : (k : ℕ) < l := h
  have hl := l.isLt
  rcases w929171.w963096 v with ⟨t, ht⟩ | rfl
  · rw [w929171.w604562 ht, w929171.w403379 ht, w929171.w266464, if_neg (by omega)]
  · rw [w929171.w008059, w929171.w915297, w929171.w672327 _ _ _ _ (by omega),
      mul_zero, zero_mul]

theorem w957155 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) :
    (w140787 (R := ℝ) r v * w056814 r v) l l = sd r v l := by
  rcases w929171.w963096 v with ⟨t, ht⟩ | rfl
  · rw [w929171.w604562 ht, w929171.w403379 ht, w929171.w266464, if_pos le_rfl,
      Nat.sub_self, coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_C, eval_pow, eval_add, eval_X, mul_zero, add_zero, sd]
  · rw [w929171.w008059, w929171.w915297, w929171.w612343, w929171.w044059]
    rfl

theorem w284641 (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : (1 / 3 : ℝ) ^ r ≤ sd r v l := by
  have hlr : (l : ℕ) ≤ r := Nat.lt_succ_iff.mp l.isLt
  have h1 : (1 : ℝ) ≤ Real.sqrt ((r.choose l : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact_mod_cast Nat.choose_pos hlr
  have h2 := w929171.w961581 v
  have h3 := w929171.w137518 v
  have e : (1 / 3 : ℝ) ^ r = 1 * (1 / 3) ^ (r - (l : ℕ)) * (1 / 3) ^ (l : ℕ) := by
    rw [one_mul, ← pow_add, Nat.sub_add_cancel hlr]
  rw [e, sd]
  gcongr

theorem w646358 (r : ℕ) (v : Fin 3) : IsUnit (w056814 r v).det := by
  have hT : (w140787 (R := ℝ) r v * w056814 r v).det = ∏ l, sd r v l := by
    rw [Matrix.det_of_isLowerTriangular _
      (by intro i j h; exact w002446 r v (OrderDual.toDual_lt_toDual.mp h))]
    exact Finset.prod_congr rfl fun l _ => w957155 r v l
  have w713276 : (w140787 (R := ℝ) r v * w056814 r v).det ≠ 0 := by
    rw [hT]
    exact Finset.prod_ne_zero_iff.mpr fun l _ =>
      (lt_of_lt_of_le (by positivity) (w284641 r v l)).ne'
  rw [Matrix.det_mul] at w713276
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul w713276)

theorem w965016 (r : ℕ) : IsUnit (w305943 r).det := by
  rw [← w086327.w598965 r 0, Matrix.det_mul, Matrix.det_transpose]
  exact (w646358 r 0).mul (w646358 r 0)

theorem w187931 (r : ℕ) (v : Fin 3) : (w056814 r v)⁻¹ = (w056814 r v)ᵀ * (w305943 r)⁻¹ := by
  have h1 : (w056814 r v)⁻¹ * w056814 r v = 1 := Matrix.nonsing_inv_mul _ (w646358 r v)
  have h2 : w305943 r * (w305943 r)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (w965016 r)
  calc (w056814 r v)⁻¹ = (w056814 r v)⁻¹ * (w305943 r * (w305943 r)⁻¹) := by rw [h2, Matrix.mul_one]
    _ = ((w056814 r v)⁻¹ * w056814 r v) * (w056814 r v)ᵀ * (w305943 r)⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc            (w056814 r v),
          w086327.w598965]
    _ = (w056814 r v)ᵀ * (w305943 r)⁻¹ := by rw [h1, Matrix.one_mul]

theorem w452068 (r : ℕ) (y : Fin (r + 1) → ℝ) : w305943 r *ᵥ ((w305943 r)⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (w965016 r), Matrix.one_mulVec]

theorem w087487 (r : ℕ) (v : Fin 3) (y : Fin (r + 1) → ℝ) :
    ∑ l, ((w056814 r v)⁻¹ *ᵥ y) l ^ 2 = w553413 r y := by
  have h := w929171.w503670 (w056814 r v) (fun _ => 1) ((w305943 r)⁻¹ *ᵥ y)
  rw [Matrix.diagonal_one, Matrix.mul_one, w086327.w598965, w452068,
    dotProduct_comm] at h
  rw [w187931, ← Matrix.mulVec_mulVec, w553413, ← h]
  simp only [one_mul]

theorem w057003 (r : ℕ) (y : Fin (r + 1) → ℝ) :
    ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((w056814 r v)⁻¹ *ᵥ y) l ^ 2 =
      r * w553413 r y := by
  have w573381 : ∀ v, ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * ((w056814 r v)⁻¹ *ᵥ y) l ^ 2 =
      ((w305943 r)⁻¹ *ᵥ y) ⬝ᵥ ((w056814 r v * Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) *
        (w056814 r v)ᵀ) *ᵥ ((w305943 r)⁻¹ *ᵥ y)) := fun v => by
    rw [w187931, ← Matrix.mulVec_mulVec]
    exact w929171.w503670 _ _ _
  simp only [w573381]
  refine (w929171.w704594 v599770 (fun v => w056814 r v *
    Matrix.diagonal (fun l : Fin (r + 1) => (r : ℝ) - ((l : ℕ) : ℝ)) * (w056814 r v)ᵀ)
    ((w305943 r)⁻¹ *ᵥ y)).trans ?_
  beta_reduce
  rw [w086327.w172460, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    w452068, w553413, dotProduct_comm]

theorem w992593 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (r : ℕ) (y : Fin (r + 1) → ℝ),
    w553413 r y ≤ C ^ r * ∑ l, y l ^ 2 ∧ ∑ l, y l ^ 2 ≤ C ^ r * w553413 r y := by
  obtain ⟨K, hK, hb⟩ := w979706.w548472
  refine ⟨K, hK, fun r y => ?_⟩
  have hy : w056814 r 2 *ᵥ ((w056814 r 2)⁻¹ *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (w646358 r 2), Matrix.one_mulVec]
  have hq := w087487 r 2 y
  obtain ⟨h1, h2⟩ := hb r ((w056814 r 2)⁻¹ *ᵥ y)
  rw [hy, hq] at h1
  rw [hy, hq] at h2
  exact ⟨h2, h1⟩

theorem w241616 (r : ℕ) (v v' : Fin 3) :
    ∑ l, Real.log (sd r v l) = ∑ l, Real.log (sd r v' l) :=
  w714417.w241616 r v v'

theorem w474348 (r : ℕ) (v' : Fin 3) :
    ∑ v, v599770 v * ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * Real.log (sd r v l) =
      r * ∑ l, Real.log (sd r v' l) + (w625294 r : ℝ) * w868153 :=
  w714417.w474348 r v'

theorem w293291 : ∑ v, v599770 v * Real.log (la v ^ 2 / Real.sqrt det) / 2 = w868153 :=
  w714417.w293291

end w920300.Filter
