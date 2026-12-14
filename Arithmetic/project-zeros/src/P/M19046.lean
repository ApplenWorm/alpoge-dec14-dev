module
public import P.M48366

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v359527.w134787.w377994

open w883580

theorem w112557 (A : ℕ) : ∃ c : ℕ, ∀ (sc : w816080) (ce : ℕ), 2 ≤ ce → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
    Θ ^ (-((A + 1 : ℕ) : ℝ)) + ((10 * r : ℝ≥0) : ℝ) * (w648824.v670591 sc 4 * √((r + 1 : ℕ) : ℝ)) +
        ((r : ℝ≥0) : ℝ) * ((1 + ((10 : ℝ≥0) : ℝ)) * (10 * √(sc.e * sc.T * ((r + 1 : ℕ) : ℝ)))) ≤
      Θ ^ (-(A : ℝ)) := by
  refine ⟨81 * (A + 4), ?_⟩
  intro sc ce hce he Θ r w156941 hΘ w671688
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w650868 : (1 : ℝ) ≤ Θ := by linarith
  have w404670 : (0 : ℝ) < sc.T := by linarith [sc.w487912]
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hy : Θ ^ (-(A : ℝ)) = (Θ ^ A)⁻¹ := by rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
  have hy1 : Θ ^ (-((A + 1 : ℕ) : ℝ)) = (Θ ^ (A + 1))⁻¹ := by rw [Real.rpow_neg w423507.le, Real.rpow_natCast]
  have hc1 : ((10 * r : ℝ≥0) : ℝ) = 10 * r := by push_cast; ring
  have w009678 : ((r : ℝ≥0) : ℝ) = r := by simp
  have hc3 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  have w148024 : ((r + 1 : ℕ) : ℝ) = r + 1 := by push_cast; ring
  rw [hy, hy1, hc1, w009678, hc3, w148024]
  set Q := (Θ ^ A)⁻¹ with hQ
  have w307765 : 0 < Q := inv_pos.2 (pow_pos w423507 A)
  have w368823 : (0 : ℝ) < Θ ^ 4 := pow_pos w423507 4
  set u := (Θ ^ 4)⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 w368823
  have w573712 : Θ * Θ * u ≤ 1 / 10000 := by
    have h4 : Θ * Θ * u = (Θ ^ 2)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have w699905 : Θ * u ≤ 1 / 1000000 := by
    have h4 : Θ * u = (Θ ^ 3)⁻¹ := by rw [hu]; field_simp
    rw [h4]
    have : (1000000 : ℝ) ≤ Θ ^ 3 := by nlinarith
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    simpa using this
  have t1 : (Θ ^ (A + 1))⁻¹ ≤ Q / 100 := by
    rw [pow_succ, mul_inv, hQ]
    have : Θ⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ w423507 (by norm_num)]; simpa using hΘ
    have hQ' := w307765.le
    rw [hQ] at hQ'
    nlinarith
  have w032394 : w648824.v670591 sc 4 ≤ Q * u := by
    have w236722 : Θ ^ (81 * (A + 4)) ≤ sc.T := w671688
    unfold w648824.v670591
    have w592849 : -((1 / 3 : ℝ) ^ 4) = -(1 / 81 : ℝ) := by norm_num
    rw [w592849]
    calc sc.T ^ (-(1 / 81 : ℝ)) ≤ (Θ ^ (81 * (A + 4))) ^ (-(1 / 81 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos w423507 _) w236722 (by norm_num)
      _ = (Θ ^ (A + 4))⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul w423507.le, ← Real.rpow_natCast, ← Real.rpow_neg w423507.le]
          congr 1
          push_cast
          ring
      _ = Q * u := by rw [pow_add, mul_inv]
  have w801486 : 0 ≤ w648824.v670591 sc 4 := Real.rpow_nonneg w404670.le _
  have w896916 : √((r : ℝ) + 1) ≤ Θ := by
    rw [Real.sqrt_le_left w423507.le]
    nlinarith
  have hs1 : 0 ≤ √((r : ℝ) + 1) := Real.sqrt_nonneg _
  have t2 : 10 * (r : ℝ) * (w648824.v670591 sc 4 * √((r : ℝ) + 1)) ≤ Q / 1000 := by
    have h := mul_le_mul w032394 w896916 hs1 (mul_nonneg w307765.le hu0.le)
    have h' : 10 * (r : ℝ) * (w648824.v670591 sc 4 * √((r : ℝ) + 1)) ≤ 10 * Θ * (Q * u * Θ) :=
      mul_le_mul (by linarith) h (mul_nonneg w801486 hs1) (by linarith)
    have h'' : 10 * Θ * (Q * u * Θ) = 10 * Q * (Θ * Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left w573712 (by linarith : (0 : ℝ) ≤ 10 * Q)
    linarith
  have w251178 : sc.e * sc.T ≤ sc.T⁻¹ := by
    have h2 : sc.T ^ 2 ≤ sc.T ^ ce := pow_le_pow_right₀ w857782 hce
    rw [he, inv_mul_le_iff₀ (pow_pos w404670 ce)]
    calc sc.T = sc.T ^ 2 * sc.T⁻¹ := by rw [sq, mul_assoc, mul_inv_cancel₀ w404670.ne', mul_one]
      _ ≤ sc.T ^ ce * sc.T⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.2 w404670.le)
  have w836543 : sc.T⁻¹ ≤ (Θ ^ (2 * A + 10))⁻¹ := by
    have h1 : Θ ^ (2 * A + 10) ≤ Θ ^ (81 * (A + 4)) := pow_le_pow_right₀ w650868 (by omega)
    exact inv_anti₀ (pow_pos w423507 _) (h1.trans w671688)
  have w344415 : √(sc.e * sc.T * ((r : ℝ) + 1)) ≤ Q * u := by
    rw [Real.sqrt_le_left (mul_nonneg w307765.le hu0.le)]
    have w367731 : (r : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
    have w939379 : 0 ≤ sc.e * sc.T := mul_nonneg sc.w126749.le w404670.le
    calc sc.e * sc.T * ((r : ℝ) + 1) ≤ (Θ ^ (2 * A + 10))⁻¹ * Θ ^ 2 :=
          mul_le_mul (w251178.trans w836543) w367731 (by linarith) (inv_nonneg.2 (pow_pos w423507 _).le)
      _ = (Q * u) ^ 2 := by
          rw [hQ, hu]
          field_simp
          ring
  have w823203 : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Q / 1000 := by
    have hs0 : 0 ≤ √(sc.e * sc.T * ((r : ℝ) + 1)) := Real.sqrt_nonneg _
    have h' : (r : ℝ) * ((1 + 10) * (10 * √(sc.e * sc.T * ((r : ℝ) + 1)))) ≤ Θ * (110 * (Q * u)) := by
      have := mul_le_mul_of_nonneg_left w344415 (by norm_num : (0 : ℝ) ≤ 110)
      exact mul_le_mul w156941 (by linarith) (by positivity) (by linarith)
    have h'' : Θ * (110 * (Q * u)) = 110 * Q * (Θ * u) := by ring
    rw [h''] at h'
    have := mul_le_mul_of_nonneg_left w699905 (by linarith : (0 : ℝ) ≤ 110 * Q)
    linarith
  linarith

end w920300.v359527.w134787.w377994
