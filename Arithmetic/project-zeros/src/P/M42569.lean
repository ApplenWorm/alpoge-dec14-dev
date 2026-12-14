module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880

structure Base (T h Y w743383 Θ η s c K : ℝ) (n : ℕ) : Prop where
  w487912 : 100 ≤ T
  w284802 : s = T ^ (1 / 100000 : ℝ)
  w712866 : T ^ 100 ≤ h
  w005310 : h * T ≤ Y
  w625377 : 100 ≤ w743383
  w183412 : w743383 ≤ Θ
  w138282 : Θ ^ 100 ≤ s
  cn : c * Real.log (h * T) ≤ n
  w370372 : n * Real.log Y ≤ w743383
  w587033 : 4 * K ^ 2 + 100 ≤ c
  w178812 : 1 ≤ K
  w917391 : 2 ≤ n
  w890138 : 0 < η
  w410341 : η * w743383 ^ 100 ≤ 1
  w345504 : T ^ (-(1 / 2 : ℝ)) ≤ η

namespace Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem v407331 : 0 < T := by linarith [b.w487912]

theorem w398418 : 1 ≤ h := by
  have := b.w487912
  have h1 : (1 : ℝ) ≤ T ^ 100 := one_le_pow₀ (by linarith)
  linarith [b.w712866]

theorem w888788 : T ≤ h :=
  le_trans (le_self_pow₀ (by linarith [b.w487912]) (by norm_num)) b.w712866

theorem w606607 : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le b.v407331]; linarith [Real.exp_one_lt_d9, b.w487912]

theorem w882368 : 0 < h * T := mul_pos (by linarith [b.w398418]) b.v407331

theorem w943696 : Real.log T ≤ Real.log (h * T) :=
  Real.log_le_log b.v407331 (by nlinarith [b.w398418, b.w487912])

theorem w107826 : Real.log h ≤ Real.log (h * T) :=
  Real.log_le_log (by linarith [b.w398418]) (by nlinarith [b.w398418, b.w487912])

theorem w172226 : Real.log (h * T) ≤ Real.log Y := Real.log_le_log b.w882368 b.w005310

theorem w106783 : K ≤ c := by nlinarith [b.w587033, b.w178812]

theorem w568485 : 100 ≤ c := by nlinarith [b.w587033]

theorem w192369 : c * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_left b.w943696 (by linarith [b.w568485])) b.cn

theorem w804391 : (n : ℝ) ≤ w743383 := by
  have h1 : 1 ≤ Real.log Y := le_trans b.w606607 (b.w943696.trans b.w172226)
  nlinarith [b.w370372, mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) n)]

theorem w852448 : Real.log (h * T) ≤ n := by
  have h1 : 1 ≤ Real.log (h * T) := b.w606607.trans b.w943696
  nlinarith [b.cn, b.w568485, mul_le_mul_of_nonneg_right b.w568485 (by linarith : (0 : ℝ) ≤ Real.log (h * T))]

theorem w133489 : c ≤ w743383 := by
  have h1 : 1 ≤ Real.log (h * T) := b.w606607.trans b.w943696
  nlinarith [b.cn, b.w804391, mul_le_mul_of_nonneg_left h1 (by linarith [b.w568485] : (0 : ℝ) ≤ c)]

theorem w116942 : 100 * Real.log T ≤ n := by
  nlinarith [b.w192369, mul_le_mul_of_nonneg_right b.w568485 (by linarith [b.w606607] : (0 : ℝ) ≤ Real.log T)]

theorem w363519 : K * Real.log T ≤ n :=
  le_trans (mul_le_mul_of_nonneg_right b.w106783 (by linarith [b.w606607])) b.w192369

theorem w458771 : Real.log T ≤ w743383 := by nlinarith [b.w116942, b.w804391, b.w606607]

theorem w528980 : Real.log (h * T) ≤ w743383 := b.w852448.trans b.w804391

theorem w076532 : 100 ≤ Θ := le_trans b.w625377 b.w183412

theorem w803538 {k : ℕ} (hk : k ≤ 100) : Θ ^ k ≤ s :=
  le_trans (pow_le_pow_right₀ (by linarith [b.w076532]) hk) b.w138282

theorem w325827 : 100 ≤ s := le_trans b.w076532 ((pow_one Θ).symm.le.trans (b.w803538 (by norm_num)))

theorem w181625 (k : ℕ) : s ^ k = T ^ ((k : ℝ) * (1 / 100000)) := by
  rw [b.w284802, ← Real.rpow_natCast, ← Real.rpow_mul b.v407331.le, mul_comm]

theorem w853340 {k : ℕ} (hk : 2 ≤ k) : 100 * s ≤ s ^ k := by
  have := b.w325827
  calc 100 * s ≤ s * s := by nlinarith
    _ = s ^ 2 := by ring
    _ ≤ s ^ k := pow_le_pow_right₀ (by linarith) hk

theorem w106891 {k : ℕ} (hk : 1 ≤ k) : s ≤ s ^ k := le_self_pow₀ (by linarith [b.w325827]) (by omega)

theorem v278325 : T = s ^ 100000 := by rw [b.w181625]; norm_num

theorem w927737 : s ≤ T := by rw [b.v278325]; exact b.w106891 (by norm_num)

theorem w035432 {a : ℝ} {m : ℕ} (ha : a * Real.log T ≤ m * Real.log 2) : T ^ a ≤ (2 : ℝ) ^ m := by
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos b.v407331 a) (by positivity), Real.log_rpow b.v407331,
    Real.log_pow]
  exact ha

theorem w362903 {k : ℕ} (hk : (k : ℝ) ≤ c) : T ^ k ≤ (2 : ℝ) ^ (2 * n) := by
  rw [← Real.rpow_natCast]
  refine b.w035432 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  push_cast
  nlinarith [b.w192369, mul_le_mul_of_nonneg_right hk (by linarith [b.w606607] : (0 : ℝ) ≤ Real.log T),
    mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)]

end Base

namespace Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w052124 : K ≤ Θ := b.w106783.trans (b.w133489.trans b.w183412)

theorem w869442 : T ^ (-(1 / 2 : ℝ)) = (s ^ 50000)⁻¹ := by
  rw [Real.rpow_neg b.v407331.le, b.w181625]; norm_num

theorem w875194 : (s ^ 25000)⁻¹ ≤ Real.sqrt η := by
  have h1 : ((s ^ 25000)⁻¹) ^ 2 ≤ η := by
    have := b.w345504
    rw [b.w869442] at this
    calc ((s ^ 25000)⁻¹) ^ 2 = (s ^ 50000)⁻¹ := by rw [inv_pow, ← pow_mul]
      _ ≤ η := this
  calc (s ^ 25000)⁻¹ = Real.sqrt (((s ^ 25000)⁻¹) ^ 2) := by
        rw [Real.sqrt_sq (by have := b.w325827; positivity)]
    _ ≤ Real.sqrt η := Real.sqrt_le_sqrt h1

theorem w727995 : η ≤ 1 := by
  have h1 : (1 : ℝ) ≤ w743383 ^ 100 := one_le_pow₀ (by linarith [b.w625377])
  nlinarith [b.w410341, b.w890138]

theorem w636609 : η ≤ Real.sqrt η := by
  have h := b.w727995
  have h0 := b.w890138
  calc η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
    _ ≤ Real.sqrt η * 1 := by
        gcongr
        exact Real.sqrt_le_one.mpr h
    _ = Real.sqrt η := mul_one _

theorem w263107 {x : ℝ} (hx : x ≤ K * Θ ^ 2) : x * T ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt η / 100 := by
  rw [b.w869442]
  have hs := b.w325827
  have hΘ := b.w076532
  have hK := b.w052124
  have h1 : 100 * (K * Θ ^ 2) ≤ s ^ 25000 := by
    calc 100 * (K * Θ ^ 2) ≤ Θ * (Θ * Θ ^ 2) := by
          have hK0 : 0 ≤ K := by linarith [b.w178812]
          have h2 : 0 ≤ Θ ^ 2 := sq_nonneg _
          nlinarith [mul_le_mul_of_nonneg_right hK h2, mul_nonneg hK0 h2]
      _ = Θ ^ 4 := by ring
      _ ≤ s := b.w803538 (by norm_num)
      _ ≤ s ^ 25000 := b.w106891 (by norm_num)
  have hpos : 0 < s ^ 25000 := by positivity
  have e : (s ^ 50000)⁻¹ = (s ^ 25000)⁻¹ * (s ^ 25000)⁻¹ := by
    rw [← mul_inv, ← pow_add]
  rw [e]
  have hsq := b.w875194
  have hinv : 0 ≤ (s ^ 25000)⁻¹ := by positivity
  by_cases hx0 : x ≤ 0
  · have : x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 (by positivity)
    have : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
    linarith
  push_neg at hx0
  have h2 : x * (s ^ 25000)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpos]; linarith
  calc x * ((s ^ 25000)⁻¹ * (s ^ 25000)⁻¹) = (x * (s ^ 25000)⁻¹) * (s ^ 25000)⁻¹ := by ring
    _ ≤ (1 / 100) * Real.sqrt η := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem w900754 : K * η * w743383 ≤ Real.sqrt η / 100 := by
  have h0 := b.w890138
  have w796717 := b.w625377
  have hK : K ≤ w743383 := b.w106783.trans b.w133489
  have hq : Real.sqrt η * w743383 ^ 50 ≤ 1 := by
    have h1 : (Real.sqrt η * w743383 ^ 50) ^ 2 ≤ 1 := by
      rw [mul_pow, Real.sq_sqrt h0.le, ← pow_mul]; exact b.w410341
    nlinarith [sq_nonneg (Real.sqrt η * w743383 ^ 50 - 1), Real.sqrt_nonneg η, pow_pos (by linarith : (0:ℝ) < w743383) 50]
  have h3 : 100 * K * w743383 ≤ w743383 ^ 50 := by
    calc 100 * K * w743383 ≤ w743383 * w743383 * w743383 := by
          have hK0 : 0 ≤ K := by linarith [b.w178812]
          nlinarith [mul_le_mul w796717 hK (by linarith) (by linarith)]
      _ = w743383 ^ 3 := by ring
      _ ≤ w743383 ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hsq : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have e : η = Real.sqrt η * Real.sqrt η := (Real.mul_self_sqrt h0.le).symm
  have h4 : 100 * K * w743383 * Real.sqrt η ≤ 1 := by nlinarith
  calc K * η * w743383 = (100 * K * w743383 * Real.sqrt η) * Real.sqrt η / 100 := by linear_combination (K * w743383) * e
    _ ≤ 1 * Real.sqrt η / 100 := by gcongr
    _ = Real.sqrt η / 100 := by ring

theorem w172089 {w089285 e : ℝ} (w004267 : Θ ^ 100 * w089285 ≤ η) (he : e ≤ w089285) (he0 : 0 ≤ e) : K * e ≤ Real.sqrt η / 100 := by
  have hK := b.w052124
  have hΘ := b.w076532
  have h1 : 100 * K ≤ Θ ^ 100 := by
    calc 100 * K ≤ Θ * Θ := by nlinarith [b.w178812]
      _ = Θ ^ 2 := by ring
      _ ≤ Θ ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : 100 * K * e ≤ η := by
    calc 100 * K * e ≤ Θ ^ 100 * w089285 := mul_le_mul h1 he he0 (by positivity)
      _ ≤ η := w004267
  linarith [b.w636609]

theorem w545131 : T⁻¹ ≤ T ^ (-(1 / 2 : ℝ)) := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [b.w487912]) (by norm_num)

end Base

end w920300.v468098.w167928.w777880
