module

public import P.M69331

@[expose] public section

noncomputable section

namespace w920300.v599355.w046837.w009977

theorem w334988 (σ : Type) [Fintype σ] (N : ℕ) :
    ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) = 2 * ((Fintype.card σ : ℝ) * N) := by
  push_cast [Fintype.card_sum]
  ring

theorem w201572 (σ : Type) [Fintype σ] (N : ℕ) :
    Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt ((Fintype.card σ : ℝ) * N) := by
  rw [w334988, Real.sqrt_mul (by norm_num)]

theorem w946168 {σ : Type} [Fintype σ] {N : ℕ} {Θ : ℝ} (hk : (Fintype.card σ : ℝ) ≤ Θ) (hΘ : 1 ≤ Θ) :
    Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) ≤ 3 / 2 * (Θ * Real.sqrt N) := by
  rw [w201572, Real.sqrt_mul (Nat.cast_nonneg _)]
  have w155282 : Θ ≤ Θ ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left (by linarith) hΘ
  have hk' : Real.sqrt (Fintype.card σ : ℝ) ≤ Θ :=
    (Real.sqrt_le_sqrt (by linarith : (Fintype.card σ : ℝ) ≤ Θ ^ 2)).trans_eq (Real.sqrt_sq (by linarith))
  have h2 : Real.sqrt 2 ≤ 3 / 2 :=
    (Real.sqrt_le_sqrt (by norm_num : (2 : ℝ) ≤ (3 / 2) ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
  exact mul_le_mul h2 (mul_le_mul_of_nonneg_right hk' (Real.sqrt_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by norm_num)

theorem w143625 {σ : Type} [Fintype σ] {N : ℕ} {T e X Y : ℝ} (hT : 0 < T)
    (w036682 : (e + 2 / T + X) * Real.sqrt 2 + 2 / T ≤ Y) :
    (e + 2 / T + X) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) +
        Real.sqrt (∑ _k : σ × Fin N, (2 / T) ^ 2) ≤ Y * Real.sqrt (Fintype.card (σ × Fin N)) := by
  have hsum : Real.sqrt (∑ _k : σ × Fin N, (2 / T) ^ 2) = 2 / T * Real.sqrt ((Fintype.card σ : ℝ) * N) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity), Nat.cast_mul]
    ring
  rw [w201572, hsum, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  calc (e + 2 / T + X) * (Real.sqrt 2 * Real.sqrt ((Fintype.card σ : ℝ) * N)) +
        2 / T * Real.sqrt ((Fintype.card σ : ℝ) * N)
      = ((e + 2 / T + X) * Real.sqrt 2 + 2 / T) * Real.sqrt ((Fintype.card σ : ℝ) * N) := by ring
    _ ≤ Y * Real.sqrt ((Fintype.card σ : ℝ) * N) := mul_le_mul_of_nonneg_right w036682 (Real.sqrt_nonneg _)

theorem w551092 {σ : Type} [Fintype σ] {N : ℕ} {T e : ℝ} (hT : 0 < T) (he : 0 ≤ e) :
    Real.sqrt N * (e * Real.sqrt (Fintype.card σ)) + Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N, (2 / T) ^ 2) ≤
      (e + 2 / T) * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) := by
  have hsum : Real.sqrt (∑ _k : (σ ⊕ σ) × Fin N, (2 / T) ^ 2) =
      2 / T * Real.sqrt ((Fintype.card (σ ⊕ σ) * N : ℕ) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    ring
  rw [hsum, w201572, Real.sqrt_mul (Nat.cast_nonneg (Fintype.card σ)) (N : ℝ)]
  have h1 : 1 ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
    rwa [Real.sqrt_one] at this
  have := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
    (mul_nonneg (Real.sqrt_nonneg (Fintype.card σ : ℝ)) (Real.sqrt_nonneg (N : ℝ))) h1) he
  linarith

theorem w794287 {T Θ h : ℝ} (hT : 100 ≤ T) (w671688 : Θ ≤ T) (w112154 : T ^ 8 ≤ h) :
    T ^ 9 ≤ h * T ∧ 10 ^ 6 * T ^ 6 ≤ T ^ 9 ∧ Θ * T ^ 5 ≤ T ^ 6 ∧ Θ * T ^ 6 ≤ T ^ 7 := by
  have w404670 : 0 ≤ T := by linarith
  have w828013 : (10 ^ 6 : ℝ) ≤ T ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hT 3
    norm_num at this ⊢
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right w112154 w404670
    linarith [show T ^ 9 = T ^ 8 * T by ring]
  · have := mul_le_mul_of_nonneg_left w828013 (pow_nonneg w404670 6)
    linarith [show T ^ 9 = T ^ 6 * T ^ 3 by ring]
  · have := mul_le_mul_of_nonneg_right w671688 (pow_nonneg w404670 5)
    linarith [show T ^ 6 = T * T ^ 5 by ring]
  · have := mul_le_mul_of_nonneg_right w671688 (pow_nonneg w404670 6)
    linarith [show T ^ 7 = T * T ^ 6 by ring]

end w920300.v599355.w046837.w009977
