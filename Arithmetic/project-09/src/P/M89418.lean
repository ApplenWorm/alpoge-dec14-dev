import P.M55803

namespace w439130.w824234

namespace w180488

open MvPolynomial Finset

variable {K : Type} [Field K]

theorem w883755 {m m' : Fin 1 →₀ ℕ} (h : m 0 = m' 0) : m = m' :=
  Finsupp.ext fun i => by rw [Fin.fin_one_eq_zero i]; exact h

theorem w782596 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    {ι : Type} (s : Finset ι) (f : ι → K) {B : ℝ} (hB : 0 ≤ B) (h : ∀ i ∈ s, v (f i) ≤ B) :
    v (∑ i ∈ s, f i) ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem w877722 (H : MvPolynomial (Fin 1) ℤ) (α : K) :
    aeval (fun _ => α) H = ∑ m ∈ H.support, (H.coeff m : K) * α ^ (m 0) := by
  rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  simp

variable [CharZero K] (H : MvPolynomial (Fin 1) ℤ) (α : K) (w432456 : aeval (fun _ => α) H = 0)
  {m : Fin 1 →₀ ℕ} (hm : m ∈ H.support) (hmax : ∀ m' ∈ H.support, m' 0 ≤ m 0)
include w432456 hm hmax

omit [CharZero K] hmax in
theorem w867146 :
    (H.coeff m : K) * α ^ (m 0) = -∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) := by
  rw [w877722, ← Finset.add_sum_erase _ _ hm] at w432456
  exact eq_neg_of_add_eq_zero_left w432456

omit w432456 hm in
theorem w097179 {m' : Fin 1 →₀ ℕ} (h : m' ∈ H.support.erase m) : m' 0 < m 0 :=
  lt_of_le_of_ne (hmax m' (Finset.mem_of_mem_erase h)) fun e =>
    Finset.ne_of_mem_erase h (w883755 e)

theorem v625252 : 0 < m 0 := by
  by_contra h0
  have hz : ∑ m' ∈ H.support.erase m, (H.coeff m' : K) * α ^ (m' 0) = 0 :=
    Finset.sum_eq_zero fun m' h => absurd (w097179 H hmax h) (by omega)
  have := w867146 H α w432456 hm
  rw [hz, neg_zero, show m 0 = 0 by omega, pow_zero, mul_one, Int.cast_eq_zero] at this
  exact (MvPolynomial.mem_support_iff.1 hm) this

theorem w159989 (v : AbsoluteValue K ℝ) (w573381 : ∀ z : ℤ, v z = |(z : ℝ)|) :
    |(H.coeff m : ℝ)| * max (v α) 1 ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| := by
  have hc : |(H.coeff m : ℝ)| ≤ ∑ m' ∈ H.support, |(H.coeff m' : ℝ)| :=
    Finset.single_le_sum (f := fun m' => |(H.coeff m' : ℝ)|) (fun _ _ => abs_nonneg _) hm
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact hc
  rw [max_eq_left h.le]
  have hpos := v625252 H α w432456 hm hmax
  have key : |(H.coeff m : ℝ)| * v α ^ (m 0) ≤
      (∑ m' ∈ H.support, |(H.coeff m' : ℝ)| - |(H.coeff m : ℝ)|) * v α ^ (m 0 - 1) := by
    have e := congrArg v (w867146 H α w432456 hm)
    rw [map_mul, map_pow, w573381, AbsoluteValue.map_neg] at e
    rw [e, ← Finset.sum_erase_eq_sub hm, Finset.sum_mul]
    refine (AbsoluteValue.sum_le v _ _).trans (Finset.sum_le_sum fun m' h' => ?_)
    rw [map_mul, map_pow, w573381]
    have := w097179 H hmax h'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.le (by omega)) (abs_nonneg _)
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  have := le_of_mul_le_mul_right (calc
    (|(H.coeff m : ℝ)| * v α) * v α ^ (m 0 - 1) = |(H.coeff m : ℝ)| * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ _ := key) hT
  linarith [abs_nonneg (H.coeff m : ℝ)]

theorem w674654 (v : AbsoluteValue K ℝ) (hna : ∀ x y, v (x + y) ≤ max (v x) (v y))
    (w573381 : ∀ z : ℤ, v z ≤ 1) : v (H.coeff m : K) * max (v α) 1 ≤ 1 := by
  rcases le_or_gt (v α) 1 with h | h
  · rw [max_eq_right h, mul_one]
    exact w573381 _
  rw [max_eq_left h.le]
  have hpos := v625252 H α w432456 hm hmax
  have key : v (H.coeff m : K) * v α ^ (m 0) ≤ v α ^ (m 0 - 1) := by
    have e := congrArg v (w867146 H α w432456 hm)
    rw [map_mul, map_pow, AbsoluteValue.map_neg] at e
    rw [e]
    refine w782596 v hna _ _ (pow_nonneg (v.nonneg _) _) fun m' h' => ?_
    rw [map_mul, map_pow]
    have := w097179 H hmax h'
    calc v (H.coeff m' : K) * v α ^ (m' 0) ≤ 1 * v α ^ (m 0 - 1) :=
          mul_le_mul (w573381 _) (pow_le_pow_right₀ h.le (by omega)) (pow_nonneg (v.nonneg _) _) zero_le_one
      _ = v α ^ (m 0 - 1) := one_mul _
  have hT : 0 < v α ^ (m 0 - 1) := pow_pos (by linarith) _
  have ht : v α ^ (m 0) = v α ^ (m 0 - 1) * v α := by
    rw [← pow_succ]
    congr 1
    omega
  rw [ht] at key
  exact le_of_mul_le_mul_right (calc
    (v (H.coeff m : K) * v α) * v α ^ (m 0 - 1) = v (H.coeff m : K) * (v α ^ (m 0 - 1) * v α) := by ring
    _ ≤ v α ^ (m 0 - 1) := key
    _ = 1 * v α ^ (m 0 - 1) := (one_mul _).symm) hT

end w180488

end w439130.w824234
