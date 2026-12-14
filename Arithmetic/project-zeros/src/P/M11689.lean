module
public import P.M24752

@[expose] public section

noncomputable section

namespace w920300.v359527.w664613.w838099

open w883580

theorem w538349 {Θ : ℝ} (hΘ : 2 ≤ Θ) (k : ℕ) : (k : ℝ) ≤ Θ ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ Θ ^ k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

theorem w488244 {Θ x s : ℝ} {a n : ℕ} (hΘ : 1 ≤ Θ) (hx0 : 0 ≤ x) (hx : x ≤ Θ ^ a)
    (hn : (n : ℝ) ≤ s) : x ^ n ≤ Θ ^ ((a : ℝ) * s) := by
  calc x ^ n ≤ (Θ ^ a) ^ n := pow_le_pow_left₀ hx0 hx n
    _ = Θ ^ ((a : ℝ) * n) := by rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul]
    _ ≤ Θ ^ ((a : ℝ) * s) :=
      Real.rpow_le_rpow_of_exponent_le hΘ (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg a))

theorem w132195 {Θ T : ℝ} (hΘ : 100 ≤ Θ) (hT : T ≤ Real.exp Θ) : T ≤ Θ ^ Θ := by
  have w511562 : 0 < Θ := by linarith
  have w463900 : 1 ≤ Real.log Θ := by
    rw [Real.le_log_iff_exp_le w511562]
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  rw [Real.rpow_def_of_pos w511562]
  calc T ≤ Real.exp Θ := hT
    _ ≤ Real.exp (Real.log Θ * Θ) := Real.exp_le_exp.mpr (by nlinarith)

theorem w338708 {Θ T : ℝ} (hΘ : 0 ≤ Θ) (w404670 : 0 ≤ T) (hT : T ≤ Θ ^ Θ) (k : ℕ) :
    T ^ k ≤ Θ ^ ((k : ℝ) * Θ) := by
  calc T ^ k ≤ (Θ ^ Θ) ^ k := pow_le_pow_left₀ w404670 hT k
    _ = Θ ^ ((k : ℝ) * Θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ, mul_comm (k : ℝ)]

theorem w731566 {C w110973 w879939 c m κ : ℕ} (hc : (4 * C + 6) * w110973 + 2 * C + 2 * w879939 ≤ c) {sc : w816080} {Θ ε : ℝ}
    (hΘ : 100 ≤ Θ) (hε : ε = Θ ^ (-(C : ℝ))) (hm : (m : ℝ) ≤ Θ) (hκ : (κ : ℝ) ≤ 2 * Θ ^ (2 * C))
    (w017821 : sc.T ≤ Real.exp Θ) {N₁ q' : ℕ} (hN₁ : Θ ^ ((c : ℝ) * Θ) ≤ N₁)
    (hq' : (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q') :
    ((w110973 : ℝ) / ε) ^ (2 * m) * sc.T ^ w879939 ≤ N₁ ∧
      (N₁ : ℝ) * (w110973 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * w110973) * sc.T ^ (2 * w879939) ≤ q' := by
  have w423507 : 0 ≤ Θ := by linarith
  have w511562 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have w155282 : 2 ≤ Θ := by linarith
  have w404670 : 0 ≤ sc.T := by linarith [sc.w487912]
  have w154061 : sc.T ≤ Θ ^ Θ := w132195 hΘ w017821
  have hc' : ((4 * C + 6) * w110973 + 2 * C + 2 * w879939 : ℝ) ≤ c := by exact_mod_cast hc
  have w819175 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have w152926 : (0 : ℝ) ≤ w110973 := Nat.cast_nonneg w110973
  have w187431 : (0 : ℝ) ≤ w879939 := Nat.cast_nonneg w879939
  have w763118 : (w110973 : ℝ) ≤ Θ ^ w110973 := w538349 w155282 w110973
  constructor
  · have w157548 : (w110973 : ℝ) / ε = w110973 * Θ ^ C := by
      rw [hε, Real.rpow_neg w423507, div_inv_eq_mul, Real.rpow_natCast]
    have w671926 : 0 ≤ (w110973 : ℝ) / ε := by rw [w157548]; positivity
    have hA : (w110973 : ℝ) / ε ≤ Θ ^ (C + w110973) := by
      rw [w157548, pow_add, mul_comm (Θ ^ C)]
      exact mul_le_mul_of_nonneg_right w763118 (by positivity)
    have h1 : ((w110973 : ℝ) / ε) ^ (2 * m) ≤ Θ ^ (((C + w110973 : ℕ) : ℝ) * (2 * Θ)) :=
      w488244 w650868 w671926 hA (by push_cast; linarith)
    have h2 : sc.T ^ w879939 ≤ Θ ^ ((w879939 : ℝ) * Θ) := w338708 w423507 w404670 w154061 w879939
    have w740289 : 2 * (C : ℝ) + 2 * w110973 + w879939 ≤ c := by nlinarith [mul_nonneg w819175 w152926]
    have w354342 : ((C + w110973 : ℕ) : ℝ) * (2 * Θ) + w879939 * Θ ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 w740289) w423507]
    calc ((w110973 : ℝ) / ε) ^ (2 * m) * sc.T ^ w879939
        ≤ Θ ^ (((C + w110973 : ℕ) : ℝ) * (2 * Θ)) * Θ ^ ((w879939 : ℝ) * Θ) :=
          mul_le_mul h1 h2 (pow_nonneg w404670 _) (Real.rpow_nonneg w423507 _)
      _ = Θ ^ (((C + w110973 : ℕ) : ℝ) * (2 * Θ) + w879939 * Θ) := (Real.rpow_add w511562 _ _).symm
      _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le w650868 w354342
      _ ≤ N₁ := hN₁
  · have w428159 : (κ : ℝ) * m ≤ Θ ^ (2 * C + 2) := by
      have hP : 0 ≤ Θ ^ (2 * C) := by positivity
      have h := mul_le_mul hκ hm (Nat.cast_nonneg m) (by positivity)
      have h' : 2 * Θ ^ (2 * C) * Θ ≤ Θ ^ (2 * C + 2) := by
        rw [pow_succ, pow_succ]
        nlinarith [mul_nonneg hP w423507]
      linarith
    have g1 : (w110973 : ℝ) ^ (2 * m) ≤ Θ ^ ((w110973 : ℝ) * (2 * Θ)) :=
      w488244 w650868 w152926 w763118 (by push_cast; linarith)
    have g2 : ((κ : ℝ) * m) ^ (2 * w110973) ≤ Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * w110973)) :=
      w488244 w650868 (by positivity) w428159 (by norm_num)
    have w731638 : sc.T ^ (2 * w879939) ≤ Θ ^ (((2 * w879939 : ℕ) : ℝ) * Θ) :=
      w338708 w423507 w404670 w154061 _
    have w740289 : (4 * C + 6) * (w110973 : ℝ) + 2 * w879939 ≤ c := by linarith
    have w354342 : (w110973 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * w110973) + ((2 * w879939 : ℕ) : ℝ) * Θ
        ≤ c * Θ := by
      push_cast
      nlinarith [mul_nonneg (sub_nonneg.2 w740289) w423507,
        mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C + 4) w152926) (sub_nonneg.2 w650868)]
    have hB : (w110973 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * w110973) * sc.T ^ (2 * w879939)
        ≤ Θ ^ ((c : ℝ) * Θ) := by
      calc (w110973 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * w110973) * sc.T ^ (2 * w879939)
          ≤ Θ ^ ((w110973 : ℝ) * (2 * Θ)) * Θ ^ (((2 * C + 2 : ℕ) : ℝ) * (2 * w110973))
              * Θ ^ (((2 * w879939 : ℕ) : ℝ) * Θ) :=
            mul_le_mul (mul_le_mul g1 g2 (by positivity) (Real.rpow_nonneg w423507 _)) w731638
              (pow_nonneg w404670 _) (mul_nonneg (Real.rpow_nonneg w423507 _) (Real.rpow_nonneg w423507 _))
        _ = Θ ^ ((w110973 : ℝ) * (2 * Θ) + ((2 * C + 2 : ℕ) : ℝ) * (2 * w110973)
              + ((2 * w879939 : ℕ) : ℝ) * Θ) := by
            rw [Real.rpow_add w511562, Real.rpow_add w511562]
        _ ≤ Θ ^ ((c : ℝ) * Θ) := Real.rpow_le_rpow_of_exponent_le w650868 w354342
    calc (N₁ : ℝ) * (w110973 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * w110973) * sc.T ^ (2 * w879939)
        = N₁ * ((w110973 : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * w110973) * sc.T ^ (2 * w879939)) := by ring
      _ ≤ N₁ * Θ ^ ((c : ℝ) * Θ) := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
      _ ≤ q' := hq'

end w920300.v359527.w664613.w838099

end
