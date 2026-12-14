module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section
namespace w920300.v850939.w987104

theorem w672425 {T w809109 R nb δ S : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ w809109) (w251034 : w809109 ^ 10 ≤ T)
    (hR : 1 ≤ R) (hnb : 1 ≤ nb) (w209696 : nb * R ≤ T) (hδ : δ = 1 / T ^ 2)
    (hS : S = nb * (w809109 * R + 2 * δ)) :
    nb * (w809109 * R * Real.log (2 * R / δ)) + nb * (w809109 * S * Real.log (2 * S / δ)) ≤ w809109 * T ^ 3 := by
  have w404670 : 0 < T := by linarith
  have w522544 : 0 < δ := by rw [hδ]; positivity
  have hc0 : 0 ≤ w809109 := by linarith
  have w942893 : 0 ≤ nb := by linarith
  have w346482 : nb ≤ T := by nlinarith
  have w872417 : w809109 ≤ T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) w251034
  have w903400 : δ * T ^ 2 = 1 := by rw [hδ]; field_simp
  have w319086 : nb * δ ≤ 1 := by
    have : nb * δ ≤ T * δ := mul_le_mul_of_nonneg_right w346482 w522544.le
    have h2 : T * δ ≤ 1 := by nlinarith
    linarith
  have hRS : R ≤ S := by
    rw [hS]
    have h1 : R ≤ w809109 * R := by nlinarith
    have h2 : w809109 * R ≤ nb * (w809109 * R) := by nlinarith
    nlinarith
  have hS2 : S ≤ 2 * w809109 * T := by
    rw [hS]
    have h1 : nb * (w809109 * R) ≤ w809109 * T := by nlinarith
    nlinarith
  have hS0 : 0 < S := by linarith
  have w132534 : 1 ≤ 2 * R / δ := by
    rw [le_div_iff₀ w522544]
    have : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; nlinarith
    linarith
  have w594416 : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by linarith) (div_le_div_of_nonneg_right (by linarith) w522544.le)
  have w117617 : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg w132534
  have w262360 : 0 ≤ Real.log (2 * S / δ) := le_trans w117617 w594416
  have hx : 2 * S / δ ≤ T ^ 5 := by
    rw [div_le_iff₀ w522544]
    have h4 : 4 * w809109 ≤ T ^ 2 := by nlinarith
    have e : T ^ 5 * δ = T ^ 3 := by
      have : T ^ 5 * δ = T ^ 3 * (δ * T ^ 2) := by ring
      rw [this, w903400, mul_one]
    rw [e]
    nlinarith
  have w518418 : Real.log (2 * S / δ) ≤ 5 * Real.log T := by
    have e : 5 * Real.log T = Real.log (T ^ 5) := by rw [Real.log_pow]; norm_num
    rw [e]
    exact Real.log_le_log (by positivity) hx
  have w494859 : 0 < √T := Real.sqrt_pos.mpr w404670
  have w154330 : Real.log T ≤ 2 * √T := by
    have e : Real.log T = 2 * Real.log √T := by
      rw [Real.log_sqrt w404670.le]; ring
    rw [e]
    have := Real.log_le_sub_one_of_pos w494859
    linarith
  have w560937 : 40 * w809109 ≤ √T := by
    rw [Real.le_sqrt (by positivity) w404670.le]
    have w376869 : (1600 : ℝ) ≤ w809109 ^ 8 := by
      have : (100 : ℝ) ^ 8 ≤ w809109 ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
      nlinarith
    have e : w809109 ^ 10 = w809109 ^ 2 * w809109 ^ 8 := by ring
    nlinarith [sq_nonneg w809109]
  have w590891 : Real.log (2 * S / δ) ≤ 10 * √T := by linarith
  have hA : nb * (w809109 * R * Real.log (2 * R / δ)) ≤ nb * (w809109 * S * Real.log (2 * S / δ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hRS hc0) w594416 w117617
      (by positivity)) w942893
  have hB : nb * (w809109 * S * Real.log (2 * S / δ)) ≤ T * (w809109 * (2 * w809109 * T) * (10 * √T)) :=
    mul_le_mul w346482 (mul_le_mul (mul_le_mul_of_nonneg_left hS2 hc0) w590891 w262360 (by positivity))
      (by positivity) w404670.le
  have w050335 : √T * √T = T := Real.mul_self_sqrt w404670.le
  have hC : 2 * (T * (w809109 * (2 * w809109 * T) * (10 * √T))) ≤ w809109 * T ^ 3 := by
    have e : 2 * (T * (w809109 * (2 * w809109 * T) * (10 * √T))) = w809109 * T ^ 2 * ((40 * w809109) * √T) := by ring
    rw [e]
    have h1 : (40 * w809109) * √T ≤ √T * √T := mul_le_mul_of_nonneg_right w560937 w494859.le
    rw [w050335] at h1
    have : w809109 * T ^ 2 * ((40 * w809109) * √T) ≤ w809109 * T ^ 2 * T :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  linarith

theorem w626068 {T w809109 ε K nb δ w649985 : ℝ} (hT : 100 ≤ T) (hc : 100 ≤ w809109) (hε : 0 ≤ ε) (hK : 1 ≤ K)
    (w942893 : 0 ≤ nb) (w346482 : nb ≤ T) (hδ : δ = 1 / T ^ 2) (w264161 : 0 ≤ w649985)
    (hS2 : w649985 ≤ 2 * (w809109 + 1) ^ 2 * ε ^ 2 * K + 2 * nb * δ ^ 2) :
    √w649985 + nb * δ + 4 * nb * δ ≤ 4 * w809109 * (ε + 1 / T) * √K := by
  have w404670 : 0 < T := by linarith
  set t : ℝ := 1 / T with ht
  have w846707 : 0 < t := by positivity
  have w038255 : t ≤ 1 / 100 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) hT
  have w523957 : δ = t ^ 2 := by rw [hδ, ht]; ring
  have w358040 : nb * t ≤ 1 := by
    rw [ht, mul_one_div, div_le_one w404670]; exact w346482
  have hsK : 1 ≤ √K := by rw [Real.one_le_sqrt]; exact hK
  have w371099 : √K ^ 2 = K := Real.sq_sqrt (by linarith)
  have w319086 : nb * δ ≤ t := by
    rw [w523957]
    have : nb * t ^ 2 = (nb * t) * t := by ring
    rw [this]
    nlinarith
  have w969232 : 2 * nb * δ ^ 2 ≤ 4 * t ^ 2 := by
    rw [w523957]
    have e : 2 * nb * (t ^ 2) ^ 2 = 2 * (nb * t) * t ^ 3 := by ring
    rw [e]
    have h3 : t ^ 3 ≤ t ^ 2 := by nlinarith
    nlinarith [pow_pos w846707 3]
  have hsq : √w649985 ≤ 2 * w809109 * ε * √K + 2 * t := by
    have w162088 : w649985 ≤ (2 * w809109 * ε * √K + 2 * t) ^ 2 := by
      have e : (2 * w809109 * ε * √K + 2 * t) ^ 2 =
          4 * w809109 ^ 2 * ε ^ 2 * √K ^ 2 + 8 * w809109 * ε * √K * t + 4 * t ^ 2 := by ring
      rw [w371099] at e
      rw [e]
      have h1 : 2 * (w809109 + 1) ^ 2 * ε ^ 2 * K ≤ 4 * w809109 ^ 2 * ε ^ 2 * K := by
        have : 2 * (w809109 + 1) ^ 2 ≤ 4 * w809109 ^ 2 := by nlinarith
        have h0 : 0 ≤ ε ^ 2 * K := by positivity
        nlinarith
      have h2 : 0 ≤ 8 * w809109 * ε * √K * t := by positivity
      linarith
    calc √w649985 ≤ √((2 * w809109 * ε * √K + 2 * t) ^ 2) := Real.sqrt_le_sqrt w162088
      _ = 2 * w809109 * ε * √K + 2 * t := Real.sqrt_sq (by positivity)
  have hfin : 2 * w809109 * ε * √K + 7 * t ≤ 4 * w809109 * (ε + t) * √K := by
    have e : 4 * w809109 * (ε + t) * √K = 4 * w809109 * ε * √K + 4 * w809109 * √K * t := by ring
    rw [e]
    have h1 : 0 ≤ 2 * w809109 * ε * √K := by positivity
    have h2 : 7 * t ≤ 4 * w809109 * √K * t := by
      have : (7 : ℝ) ≤ 4 * w809109 * √K := by nlinarith
      nlinarith
    linarith
  linarith

end w920300.v850939.w987104
