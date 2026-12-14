module
public import P.M09036
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Field.v690086.w723885
open w357961 w357961.w080701 w903466

theorem w162195 (sc : w816080) : 7 ≤ sc.Y ∧ 1 ≤ Real.log sc.Y ∧ (sc.n : ℝ) ≤ sc.T := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra w713276
    have h1 := sc.ω.w654244
    rw [Finset.not_nonempty_iff_eq_empty.1 w713276, Finset.sum_empty] at h1
    exact zero_ne_one h1
  have h7 : (7 : ℝ) ≤ sc.Y := le_trans (by exact_mod_cast sc.ω.w899016 P hP) (sc.w694196 P hP).2
  have hl : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  refine ⟨h7, hl, ?_⟩
  have hn := sc.w746105
  have w143865 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  nlinarith

theorem w001522 {T X R₀ β w268332 K n K₀ : ℝ} (hT : 100 ≤ T) (hX : w268332 * T ^ 3 = X) (w236722 : 1 ≤ w268332)
    (hR : 1 ≤ R₀) (hβ : 1 ≤ β) (hK : 0 ≤ K) (hK' : K ≤ T) (hn : 0 ≤ n) (hn' : n ≤ T) (hK₀ : 0 ≤ K₀)
    (w838098 : K₀ ≤ T) :
    2 * ((K * n + 1) * (R₀ + 2)) ≤ T ^ 3 * R₀ ∧
    (K * n + 1) * (β * T * R₀) + K₀ * (K * n + 1) * ((K * n + 1) * (R₀ + 2)) *
        Real.log (2 * ((K * n + 1) * (R₀ + 2)) / X⁻¹) ≤ β * T ^ 10 * R₀ ^ 2 * X ∧
    30 * (K * n + 1) * X⁻¹ + w268332⁻¹ / 10 ≤ 7 / 10 * w268332⁻¹ ∧
    (K * n + 1) * X⁻¹ + w268332⁻¹ / 10 ≤ w268332⁻¹ := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have hN1 : (1 : ℝ) ≤ K * n + 1 := by nlinarith
  have hN : K * n + 1 ≤ 2 * T ^ 2 := by nlinarith
  have hS : (K * n + 1) * (R₀ + 2) ≤ 6 * T ^ 2 * R₀ := by nlinarith
  have hS0 : 0 < (K * n + 1) * (R₀ + 2) := by positivity
  have w966046 : 0 < X := by rw [← hX]; positivity
  have w598021 : X⁻¹ = w268332⁻¹ * (T ^ 3)⁻¹ := by rw [← hX, mul_inv]
  have hNX : (K * n + 1) * X⁻¹ ≤ 1 / 50 * w268332⁻¹ := by
    rw [w598021]
    have h3 : (K * n + 1) * (T ^ 3)⁻¹ ≤ 1 / 50 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; nlinarith
    calc (K * n + 1) * (w268332⁻¹ * (T ^ 3)⁻¹) = (K * n + 1) * (T ^ 3)⁻¹ * w268332⁻¹ := by ring
      _ ≤ 1 / 50 * w268332⁻¹ := by gcongr
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · set S := (K * n + 1) * (R₀ + 2)
    set N := K * n + 1
    have w463900 : Real.log (2 * S / X⁻¹) ≤ 2 * S * X := by
      rw [div_inv_eq_mul]; exact Real.log_le_self (by positivity)
    have hX1 : 1 ≤ X := by rw [← hX]; exact one_le_mul_of_one_le_of_one_le w236722 (one_le_pow₀ w857782)
    have w043364 : R₀ ≤ R₀ ^ 2 := by nlinarith
    have w404670 : (0 : ℝ) ≤ T := by linarith
    have h1 : N * (β * T * R₀) ≤ 2 * β * T ^ 3 * R₀ := by
      have : 0 ≤ β * T * R₀ := by positivity
      nlinarith
    have h2 : K₀ * N * S * Real.log (2 * S / X⁻¹) ≤ K₀ * N * S * (2 * S * X) :=
      mul_le_mul_of_nonneg_left w463900 (by positivity)
    have h3 : K₀ * N * S * (2 * S * X) ≤ T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) := by
      gcongr
    have w977972 : T * (2 * T ^ 2) * (6 * T ^ 2 * R₀) * (2 * (6 * T ^ 2 * R₀) * X) = 144 * (T ^ 7 * R₀ ^ 2 * X) := by
      ring
    have hA : 0 ≤ T ^ 7 * R₀ ^ 2 * X := by positivity
    have e1 : T ^ 7 * R₀ ^ 2 * X ≤ β * (T ^ 7 * R₀ ^ 2 * X) := le_mul_of_one_le_left hA hβ
    have e2 : 2 * β * T ^ 3 * R₀ ≤ 2 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by
      have a1 : T ^ 3 ≤ T ^ 7 := pow_le_pow_right₀ w857782 (by norm_num)
      have a2 : T ^ 3 * R₀ ≤ T ^ 7 * R₀ ^ 2 := mul_le_mul a1 w043364 (by positivity) (by positivity)
      have a3 : T ^ 7 * R₀ ^ 2 ≤ T ^ 7 * R₀ ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
      have w560602 : β * (T ^ 3 * R₀) ≤ β * (T ^ 7 * R₀ ^ 2 * X) :=
        mul_le_mul_of_nonneg_left (a2.trans a3) (by linarith)
      nlinarith
    have w694113 : (146 : ℝ) * (β * (T ^ 7 * R₀ ^ 2 * X)) ≤ β * T ^ 10 * R₀ ^ 2 * X := by
      have w828013 : (146 : ℝ) ≤ T ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
        norm_num at this ⊢; linarith
      have hB : 0 ≤ β * (T ^ 7 * R₀ ^ 2 * X) := by positivity
      have : β * T ^ 10 * R₀ ^ 2 * X = T ^ 3 * (β * (T ^ 7 * R₀ ^ 2 * X)) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right w828013 hB
    linarith
  · have hk := hNX
    have hy : 0 < w268332⁻¹ := by positivity
    nlinarith
  · have hk := hNX
    have hy : 0 < w268332⁻¹ := by positivity
    nlinarith

theorem w657684 {T w268332 : ℝ} (hT : 100 ≤ T) (w236722 : 1 ≤ w268332) :
    4 * w001460 (2 * (w268332 ^ 4 * T ^ 4)⁻¹) T ≤ 3 / 10 * w268332⁻¹ := by
  have hy0 : 0 < w268332⁻¹ := by positivity
  have hy1 : w268332⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w236722
  have hu0 : 0 < T⁻¹ := by positivity
  have hu1 : T⁻¹ ≤ 1 / 100 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hT
  have w070823 : T⁻¹ * T = 1 := inv_mul_cancel₀ (by positivity)
  set y := w268332⁻¹ with hy
  set u := T⁻¹ with hu
  have ht : 2 * (w268332 ^ 4 * T ^ 4)⁻¹ = 2 * y ^ 4 * u ^ 4 := by
    rw [hy, hu, mul_inv, inv_pow, inv_pow]; ring
  rw [ht]
  have w159705 : y ^ 4 ≤ y ^ 2 := pow_le_pow_of_le_one hy0.le hy1 (by norm_num)
  have w265392 : u ^ 4 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hu3 : u ^ 3 ≤ u ^ 2 := pow_le_pow_of_le_one hu0.le (by linarith) (by norm_num)
  have hy2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0.le hy1
  have hu2 : u ^ 2 ≤ 1 / 10000 := by nlinarith
  set t := 2 * y ^ 4 * u ^ 4 with w709570
  have w846707 : 0 < t := by positivity
  have w038255 : t ≤ 1 := by
    have w747348 : y ^ 4 * u ^ 4 ≤ y ^ 2 * u ^ 2 := mul_le_mul w159705 w265392 (by positivity) (by positivity)
    have w583709 : y ^ 2 * u ^ 2 ≤ 1 * (1 / 10000) := mul_le_mul hy2 hu2 (by positivity) (by norm_num)
    rw [w709570]; nlinarith
  have hr : t ^ ((3 : ℝ) / 4) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_ge w846707 w038255 (by norm_num)
  have hs : Real.sqrt t ≤ 2 * y ^ 2 * u ^ 2 := by
    have h0 : 0 ≤ 2 * y ^ 2 * u ^ 2 := by positivity
    calc Real.sqrt t ≤ Real.sqrt ((2 * y ^ 2 * u ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [w709570]; nlinarith [pow_pos hy0 4, pow_pos hu0 4])
      _ = 2 * y ^ 2 * u ^ 2 := Real.sqrt_sq h0
  have htT : t * T = 2 * y ^ 4 * u ^ 3 := by
    rw [show t * T = 2 * y ^ 4 * u ^ 3 * (u * T) by rw [w709570]; ring, w070823, mul_one]
  have w660186 : 3 * t ^ ((3 : ℝ) / 4) + t * T ≤ (3 / 40 * y) ^ 2 := by
    rw [htT]
    have a1 : y ^ 4 * u ^ 3 ≤ y ^ 2 * u ^ 2 :=
      mul_le_mul w159705 hu3 (by positivity) (by positivity)
    have a2 : y ^ 2 * u ^ 2 ≤ y ^ 2 * (1 / 10000) := mul_le_mul_of_nonneg_left hu2 (by positivity)
    nlinarith
  unfold w001460
  have : Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ 3 / 40 * y := by
    calc Real.sqrt (3 * t ^ ((3 : ℝ) / 4) + t * T) ≤ Real.sqrt ((3 / 40 * y) ^ 2) := Real.sqrt_le_sqrt w660186
      _ = 3 / 40 * y := Real.sqrt_sq (by positivity)
  linarith

theorem w944430 {T X R₀ β w268332 N S B : ℝ} (hT : 100 ≤ T) (hX : w268332 * T ^ 3 = X) (w236722 : 1 ≤ w268332) (hR : 1 ≤ R₀)
    (hβ : 1 ≤ β) (hN1 : 1 ≤ N) (hN : N ≤ 2 * T ^ 2) (hS0 : 0 ≤ S) (hS : S ≤ 6 * T ^ 2 * R₀) (hB0 : 0 ≤ B)
    (hB : B ≤ β * T ^ 10 * R₀ ^ 2 * X) :
    8 * S * N ^ 3 * B / (w268332⁻¹ / 10) ^ 3 ≤ β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w247114 : w268332 ≤ X := by
    rw [← hX]; exact le_mul_of_one_le_right (by linarith) (one_le_pow₀ w857782)
  have w157548 : 8 * S * N ^ 3 * B / (w268332⁻¹ / 10) ^ 3 = 8 * S * N ^ 3 * B * (1000 * w268332 ^ 3) := by
    have : w268332 ≠ 0 := by positivity
    field_simp; ring
  rw [w157548]
  have h1 : 8 * S * N ^ 3 * B * (1000 * w268332 ^ 3) ≤
      8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) := by
    have w966046 : 0 ≤ X := by rw [← hX]; positivity
    have w221876 : 0 ≤ R₀ := by linarith
    have w814361 : 0 ≤ β := by linarith
    gcongr
  have h2 : 8 * (6 * T ^ 2 * R₀) * (2 * T ^ 2) ^ 3 * (β * T ^ 10 * R₀ ^ 2 * X) * (1000 * X ^ 3) =
      384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by ring
  have h3 : 384000 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) ≤ T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) := by
    have : (384000 : ℝ) ≤ T ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hT 3
      norm_num at this ⊢; linarith
    have w966046 : 0 < X := by rw [← hX]; positivity
    gcongr
  have h4 : T ^ 3 * (β * T ^ 18 * R₀ ^ 3 * X ^ 4) = β * T ^ 21 * R₀ ^ 3 * X ^ 4 := by ring
  linarith

theorem w003311 {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : w849085 n (v108763 j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold v108763; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold v108763; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold v108763
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold v108763; funext μ; simp [show ¬ m < j by omega]

end w883580.Field.v690086.w723885
