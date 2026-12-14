module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w186795

theorem w007666 {ι : Type} (S : Finset ι) (wt w942729 : ι → ℝ) {T β N z ε w809109 w731930 E₀ w748021 : ℝ} {k : ℕ}
    (hT : 2 ≤ T) (w916902 : 1 ≤ w809109) (w798550 : w809109 ^ 10 ≤ T) (hβ : 0 ≤ β) (hk : 4 ≤ k)
    (hN : 1 ≤ N) (w272951 : 1 ≤ w748021) (w333658 : 0 ≤ z) (hz : z ≤ T) (hε : 0 ≤ ε)
    (hwt : ∀ p ∈ S, 0 ≤ wt p) (w387345 : ∀ p ∈ S, 0 ≤ w942729 p)
    (w160990 : 0 ≤ E₀) (w636585 : E₀ ≤ ((T ^ k) ^ 5)⁻¹ * Real.sqrt (w748021 * N)) (w888312 : 0 ≤ w731930)
    (w895881 : w731930 ≤ ∑ p ∈ S, wt p * (min (w942729 p) (β * T) * Real.sqrt (w748021 * N * z))) :
    30 * ((T ^ k) ^ 20)⁻¹ * w731930 + 10 * w809109 * (2 * (4 * w809109 * (ε + 1 / T ^ 20) * Real.sqrt (w748021 * N)) +
        30 * ((T ^ k) ^ 20)⁻¹ + E₀ + ((T ^ k) ^ 20)⁻¹) * w731930 ≤
      N * ∑ p ∈ S, wt p * (w748021 * (80 * w809109 ^ 2 * ε * w942729 p * Real.sqrt z + β / T ^ 3)) := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have w628739 : 0 ≤ w809109 := by linarith
  have w078799 : w809109 ^ 2 ≤ T := (pow_le_pow_right₀ w916902 (by norm_num : 2 ≤ 10)).trans w798550
  have w462390 : w809109 ≤ T := by
    have : w809109 ≤ w809109 ^ 2 := by nlinarith
    linarith
  have hnN : 1 ≤ w748021 * N := by nlinarith
  have w679808 : 0 ≤ w748021 * N := by linarith
  have w350689 : 1 ≤ Real.sqrt (w748021 * N) := by
    have := Real.sqrt_le_sqrt hnN
    rwa [Real.sqrt_one] at this
  have w158765 : Real.sqrt (w748021 * N) ^ 2 = w748021 * N := Real.sq_sqrt w679808
  have hs0 : 0 ≤ Real.sqrt z := Real.sqrt_nonneg _
  have w941848 : Real.sqrt z ≤ T := by
    calc Real.sqrt z ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq w404670.le
  have hsq : Real.sqrt (w748021 * N * z) = Real.sqrt (w748021 * N) * Real.sqrt z := Real.sqrt_mul w679808 z
  rw [hsq] at w895881
  rw [one_div]
  have w630199 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ w857782 hk
  have w347298 : 1 ≤ T ^ k := one_le_pow₀ w857782
  have w739633 : T ^ 20 ≤ (T ^ k) ^ 5 := by
    calc T ^ 20 = (T ^ 4) ^ 5 := by ring
      _ ≤ (T ^ k) ^ 5 := pow_le_pow_left₀ (by positivity) w630199 5
  have w661517 : (T ^ k) ^ 5 ≤ (T ^ k) ^ 20 := pow_le_pow_right₀ w347298 (by norm_num)
  have w594631 : ((T ^ k) ^ 5)⁻¹ ≤ (T ^ 20)⁻¹ := inv_anti₀ (by positivity) w739633
  have w789391 : ((T ^ k) ^ 20)⁻¹ ≤ ((T ^ k) ^ 5)⁻¹ := inv_anti₀ (by positivity) w661517
  have hu1 : T ^ 20 * (T ^ 20)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  have hu0 : 0 < (T ^ 20)⁻¹ := by positivity
  have hF0 : 0 ≤ ((T ^ k) ^ 5)⁻¹ := by positivity
  have w522544 : 0 ≤ ((T ^ k) ^ 20)⁻¹ := by positivity
  set a := Real.sqrt (w748021 * N) with w112074
  set s := Real.sqrt z with w333378
  set u := (T ^ 20)⁻¹ with w428303
  set F := ((T ^ k) ^ 5)⁻¹ with w408452
  set δ := ((T ^ k) ^ 20)⁻¹ with w276276
  have ha0 : 0 ≤ a := by linarith
  have w428469 : (430 : ℝ) ≤ T ^ 14 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hT 14
    norm_num at this
    linarith
  have key : 430 * T ^ 6 * u ≤ 1 := by
    have w911673 : 0 ≤ T ^ 6 := by positivity
    have : 430 * T ^ 6 ≤ T ^ 20 := by
      calc 430 * T ^ 6 ≤ T ^ 14 * T ^ 6 := mul_le_mul_of_nonneg_right w428469 w911673
        _ = T ^ 20 := by ring
    calc 430 * T ^ 6 * u ≤ T ^ 20 * u := mul_le_mul_of_nonneg_right this hu0.le
      _ = 1 := hu1
  have hX : 340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F ≤ 430 * T * u := by
    have e1 : w809109 * δ ≤ T * u := mul_le_mul w462390 (w789391.trans w594631) w522544 w404670.le
    have e2 : w809109 ^ 2 * u ≤ T * u := mul_le_mul_of_nonneg_right w078799 hu0.le
    have w694113 : w809109 * F ≤ T * u := mul_le_mul w462390 w594631 hF0 w404670.le
    linarith
  have w966046 : 0 ≤ 340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F := by
    have := mul_nonneg w628739 w522544
    have := mul_nonneg (sq_nonneg w809109) hu0.le
    have := mul_nonneg w628739 hF0
    linarith
  have w888333 : (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 5 ≤ 1 := by
    calc (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 5 ≤ 430 * T * u * T ^ 5 :=
          mul_le_mul_of_nonneg_right hX (by positivity)
      _ = 430 * T ^ 6 * u := by ring
      _ ≤ 1 := key
  have w169868 : (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 2 ≤ 1 / T ^ 3 := by
    rw [le_div_iff₀ (by positivity)]
    calc (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 2 * T ^ 3
        = (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 5 := by ring
      _ ≤ 1 := w888333
  have w365658 : 30 * δ + 80 * w809109 ^ 2 * u * a + 310 * w809109 * δ + 10 * w809109 * E₀ ≤
      (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * a := by
    have r1 := mul_nonneg w522544 (sub_nonneg.2 w916902)
    have r2 := mul_nonneg (mul_nonneg w628739 w522544) (sub_nonneg.2 w350689)
    have w080042 : w809109 * E₀ ≤ w809109 * (F * a) := mul_le_mul_of_nonneg_left w636585 w628739
    nlinarith
  have w220495 : ∀ p ∈ S, ∀ m : ℝ, 0 ≤ m → m ≤ w942729 p → m ≤ β * T →
      (30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s)) ≤
        N * (w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s + β / T ^ 3)) := by
    intro p hp m hm0 hm1 w304552
    have hmas : 0 ≤ m * (a * s) := mul_nonneg hm0 (mul_nonneg ha0 hs0)
    have hc0 : 0 ≤ 80 * w809109 ^ 2 * ε * (w748021 * N) * s :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hε) w679808) hs0
    have w047994 : 80 * w809109 ^ 2 * ε * a * (m * (a * s)) ≤ N * w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s) := by
      calc 80 * w809109 ^ 2 * ε * a * (m * (a * s)) = (80 * w809109 ^ 2 * ε * (w748021 * N) * s) * m := by
            rw [← w158765]; ring
        _ ≤ (80 * w809109 ^ 2 * ε * (w748021 * N) * s) * w942729 p := mul_le_mul_of_nonneg_left hm1 hc0
        _ = N * w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s) := by ring
    have w813904 : 0 ≤ β * T := mul_nonneg hβ w404670.le
    have w260135 : (30 * δ + 80 * w809109 ^ 2 * u * a + 310 * w809109 * δ + 10 * w809109 * E₀) * (m * (a * s)) ≤
        N * w748021 * (β / T ^ 3) := by
      calc (30 * δ + 80 * w809109 ^ 2 * u * a + 310 * w809109 * δ + 10 * w809109 * E₀) * (m * (a * s))
          ≤ ((340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * a) * (m * (a * s)) :=
            mul_le_mul_of_nonneg_right w365658 hmas
        _ = (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * (w748021 * N) * (m * s) := by
            rw [← w158765]; ring
        _ ≤ (340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * (w748021 * N) * ((β * T) * T) :=
            mul_le_mul_of_nonneg_left (mul_le_mul w304552 w941848 hs0 w813904) (mul_nonneg w966046 w679808)
        _ = (w748021 * N * β) * ((340 * w809109 * δ + 80 * w809109 ^ 2 * u + 10 * w809109 * F) * T ^ 2) := by ring
        _ ≤ (w748021 * N * β) * (1 / T ^ 3) :=
            mul_le_mul_of_nonneg_left w169868 (mul_nonneg w679808 hβ)
        _ = N * w748021 * (β / T ^ 3) := by ring
    calc (30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ)) * (m * (a * s))
        = 80 * w809109 ^ 2 * ε * a * (m * (a * s)) +
          (30 * δ + 80 * w809109 ^ 2 * u * a + 310 * w809109 * δ + 10 * w809109 * E₀) * (m * (a * s)) := by ring
      _ ≤ N * w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s) + N * w748021 * (β / T ^ 3) := add_le_add w047994 w260135
      _ = N * (w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s + β / T ^ 3)) := by ring
  have w819175 : 0 ≤ 30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ) := by
    have h1 := mul_nonneg (mul_nonneg w628739 (add_nonneg hε hu0.le)) ha0
    have h2 : 0 ≤ 2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ := by nlinarith
    have h3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) w628739) h2
    linarith
  calc 30 * δ * w731930 + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ) * w731930
      = (30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ)) * w731930 := by ring
    _ ≤ (30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          ∑ p ∈ S, wt p * (min (w942729 p) (β * T) * (a * s)) := mul_le_mul_of_nonneg_left w895881 w819175
    _ = ∑ p ∈ S, wt p * ((30 * δ + 10 * w809109 * (2 * (4 * w809109 * (ε + u) * a) + 30 * δ + E₀ + δ)) *
          (min (w942729 p) (β * T) * (a * s))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ ∑ p ∈ S, wt p * (N * (w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s + β / T ^ 3))) := by
        refine Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p hp))
        exact w220495 p hp _ (le_min (w387345 p hp) (mul_nonneg hβ w404670.le)) (min_le_left _ _)
          (min_le_right _ _)
    _ = N * ∑ p ∈ S, wt p * (w748021 * (80 * w809109 ^ 2 * ε * w942729 p * s + β / T ^ 3)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => by ring)

end w883580.Field.v690086.w186795
