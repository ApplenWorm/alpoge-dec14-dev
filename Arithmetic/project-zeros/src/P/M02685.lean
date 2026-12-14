module
public import P.M30493
public import P.M19812

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498

set_option maxHeartbeats 800000 in
theorem w096514 (w809109 w229224 cS : ℕ) (c₁ : ℝ) (hc₁ : (4 * w809109 + 20 : ℝ) ≤ c₁) (c : ℕ)
    (hc : 10 ^ 6 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c) {Θ : ℝ} {w : w178017} {sc : w816080} {h η : ℝ}
    {m : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {G : ℕ}
    {E ρ o ε lo U δ zc : ℝ} {L : List ℕ}
    (hm : 1 ≤ m) (H : w369613 (c : ℝ) c Θ w sc h η m f e e' G E ρ o ε lo U δ zc)
    (hL : ∀ S ∈ L, 1 ≤ S ∧ S ≤ m) (hN : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s))
    (F : w487459 w809109 c Θ sc h η m (Fintype.card (Λ × Fin (m + 1)) : ℝ) e e' G L.sum L.length) :
    (2 * (w320304 w809109 Θ : ℝ) * w494796 sc G (w320304 w809109 Θ) ≤ 2 ^ G) ∧
    (w330231 h η m f e E + h * Real.log 2 * (∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      w807021 η m f m) + L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ)
      (Θ ^ (-c₁) / 4) (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) + L.sum * (2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) *
      Real.log (sc.T ^ 2)) + L.length * (sc.T ^ 2)⁻¹ ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) / 4) ∧
    (o + L.sum * (100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ)) + L.length * (2 * (sc.T ^ 2)⁻¹) ≤
    o + sc.T⁻¹ / 4) ∧
    (ε + L.sum * ((Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc) +
    L.length * o₁ sc ≤ Θ ^ (-c₁) / 4) ∧
    ((Θ + 2) * Real.log 2 + (Real.log (w320304 w809109 Θ) + (70 + w809109) * Real.log sc.T + 20 * Θ ^ 4) +
    (lo + (w229224 + 30) * Real.log sc.T) + (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U) ∧
    (0 ≤ w330231 h η m f e E) ∧
    (0 ≤ w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
      (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) ∧
    0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) ∧
    0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ∧ 0 ≤ (sc.T ^ 2)⁻¹ ∧
    0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ) ∧ 0 ≤ 2 * (sc.T ^ 2)⁻¹ ∧
    0 ≤ (Θ ^ 4) ^ w809109 * (Real.sqrt (w325261 (w494796 sc G (w320304 w809109 Θ))) + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) + 4 * o₁ sc ∧ 0 ≤ o₁ sc ∧
    0 ≤ Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T ∧ 0 ≤ 10 * Real.log sc.T ∧
    0 ≤ Real.log (w320304 w809109 Θ) + (70 + w809109) * Real.log sc.T + 20 * Θ ^ 4 ∧ 0 ≤ lo + (w229224 + 30) * Real.log sc.T) ∧
    (w330231 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) +
      L.sum * w713965 w809109 sc h η (Fintype.card (Λ × Fin (m + 1))) (w320304 w809109 Θ) (Θ ^ 4) (w171419 h Θ) (Θ ^ (-c₁) / 4)
        (w325261 (w494796 sc G (w320304 w809109 Θ))) (v924429 w809109 h Θ) ((h * sc.T) ^ 3) (sc.T ^ 2) +
      L.length * ((sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3)) ≤ (h * sc.T) ^ 3 / 10 ^ 10) ∧
    (∀ s ≤ m, Real.log (2 ^ e' s) + 30 * Real.log sc.T ≤
    U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) ∧
    (lo + (cS + 30) * Real.log sc.T ≤
    U - (L.sum * (Real.log (w320304 w809109 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T))) := by
  have hc' : 1000000 * (w809109 + w229224 + cS + ⌈c₁⌉₊ + 1) ≤ c := by
    have h := hc
    norm_num at h
    omega
  have w613851 : 10 ^ 6 * (w809109 + ⌈c₁⌉₊ + 1) ≤ c := by norm_num; omega
  have w295381 : (10 : ℝ) ^ 9 ≤ Θ := F.w076532
  have w650868 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) w295381
  have w423507 : (0 : ℝ) < Θ := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) F.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w905841 : (10 : ℝ) ^ 11 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) F.w487912
  have hcR : (1000000 : ℝ) ≤ c := by exact_mod_cast (show 1000000 ≤ c by omega)
  have w565757 : 0 ≤ Real.log sc.T := Real.log_nonneg w857782
  have w180663 : 1000000 * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right hcR w565757) F.w063906
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w155282 : Θ ^ 2 ≤ sc.T := F.w241964 2 (by omega)
  have w327485 : (10 : ℝ) ^ 9 * Θ ≤ Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_right w295381 w423507.le
    linarith
  have w671688 : (10 : ℝ) ^ 9 * Θ ≤ sc.T := by linarith
  have w828013 : sc.T ^ 3 ≤ h := F.T_pow 3 (by omega)
  have w592265 : sc.T ≤ sc.T ^ 3 := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ w857782 : (1 : ℝ) ≤ sc.T ^ 2) w404670.le
    linarith
  have hh : (10 : ℝ) ^ 11 ≤ h := by linarith
  have w767044 : 0 ≤ h := by linarith
  have w595136 : (0 : ℝ) ≤ L.sum := Nat.cast_nonneg _
  have hlen0 : (0 : ℝ) ≤ L.length := Nat.cast_nonneg _
  have hlen : (L.length : ℝ) ≤ 2 * Θ := F.w417895.trans F.w880545
  have w646646 : (0 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := Nat.cast_nonneg _
  have w463283 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ sc.T := by
    have h1 := Real.rpow_le_rpow_of_exponent_le w857782 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h1
    linarith [F.w219237, F.w313133, mul_le_mul_of_nonneg_left w650868 w646646]
  have w394628 : (m : ℝ) ≤ Θ := by
    have := F.w378180
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    linarith
  have w543664 : Θ⁻¹ ≤ 1 / 100 := by
    have h1 : Θ⁻¹ * Θ = 1 := inv_mul_cancel₀ w423507.ne'
    have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ Θ by linarith) (inv_nonneg.2 w423507.le)
    linarith
  have w387727 : η ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le w650868 (show -(c : ℝ) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith [F.w551512]
  obtain ⟨w102878, hD0, hD', hw0, w500811⟩ :=
    w344647 w767044 F.w890138 w387727 H.w247121 H.w079639 H.w174030 F.w938900 H.w261260 H.w435526 w650868 w394628
  obtain ⟨hK0, w416683, w075212, -⟩ := w392764 w809109 c₁ hc₁ c w613851 F
  have w966046 : 0 ≤ (sc.T ^ 2) ^ 6 * Real.log ((h * sc.T) ^ 3) :=
    mul_nonneg (by positivity)
      (Real.log_nonneg (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith) w857782)))
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = (Fintype.card Λ : ℝ) * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have w554065 : w807021 η m f m ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [hcard]
    have := w500811 m
    have : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
    linarith
  have w376021 : h * Real.log 2 * w807021 η m f m ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    rw [mul_assoc]
    have := mul_le_mul_of_nonneg_right w667311 (hw0 m)
    exact mul_le_mul_of_nonneg_left (by linarith) w767044
  have w157548 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) / (100 * Θ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) :=
    div_le_self (mul_nonneg w767044 w646646) (by linarith)
  have key : 4 * (h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2) ≤ (h * sc.T) ^ 3 / 10 ^ 10 := by
    have e0 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ≤ sc.T ^ 3 := by
      have := mul_le_mul w463283 w155282 (by positivity) w404670.le
      have h23 : sc.T ^ 2 ≤ sc.T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
      linarith
    have e1 := mul_le_mul_of_nonneg_left e0 w767044
    have e2 : 0 ≤ h * sc.T ^ 3 * (h ^ 2 - 4 * 10 ^ 10) :=
      mul_nonneg (mul_nonneg w767044 (pow_nonneg w404670.le 3))
        (by have := mul_le_mul hh hh (by norm_num) w767044; linarith)
    linarith
  have w988696 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
    le_mul_of_one_le_right (mul_nonneg w767044 w646646) (one_le_pow₀ w650868)
  have hs1 : 1 ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ (Fintype.card (Λ × Fin (m + 1)) : ℝ) by linarith [F.w313133])
    rwa [Real.sqrt_one] at this
  have hq : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ := by
    rw [Real.sqrt_mul w646646]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    calc Real.sqrt ((Θ + 2) * Real.log 2 + 1) ≤ Real.sqrt (Θ ^ 2) := Real.sqrt_le_sqrt (by
          have := mul_le_mul_of_nonneg_left w667311 (show (0 : ℝ) ≤ Θ + 2 by linarith)
          linarith)
      _ = Θ := Real.sqrt_sq w423507.le
  have w616890 : Real.log (sc.T ^ 2) = 2 * Real.log sc.T := by
    rw [Real.log_pow]
    norm_num
  have w671926 : 0 ≤ 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) := mul_nonneg (by positivity) (by rw [w616890]; linarith)
  have hA : 2000 * Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) * ((Θ + 2) * Real.log 2 + 1)) * Real.log (sc.T ^ 2) ≤ 2000 * (Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ) * (6 * Θ / 1000000) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) (by rw [w616890]; linarith)
      (by rw [w616890]; linarith) (mul_nonneg (by norm_num) (mul_nonneg (Real.sqrt_nonneg _) w423507.le))
  have w631487 := mul_le_mul F.w880545 hA w671926 (by linarith)
  have hx0 : 0 ≤ sc.T⁻¹ := inv_nonneg.2 w404670.le
  have w318454 : sc.T * sc.T⁻¹ = 1 := mul_inv_cancel₀ w404670.ne'
  have w014342 : sc.T * sc.T⁻¹ ^ 2 = sc.T⁻¹ := by rw [sq, ← mul_assoc, w318454, one_mul]
  have hyx : (sc.T ^ 2)⁻¹ = sc.T⁻¹ ^ 2 := (inv_pow sc.T 2).symm
  have hy0 : 0 ≤ (sc.T ^ 2)⁻¹ := by positivity
  have w420780 : 10 ^ 11 * sc.T⁻¹ ≤ 1 := by linarith [mul_le_mul_of_nonneg_right w905841 hx0]
  have hx2 : sc.T⁻¹ ^ 2 ≤ sc.T⁻¹ / 10 ^ 11 := by linarith [mul_le_mul_of_nonneg_left w420780 hx0]
  have hy1 : (sc.T ^ 2)⁻¹ ≤ 1 := by rw [hyx]; linarith
  have w791381 : Θ * (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ / 10 ^ 9 := by
    rw [hyx]
    linarith [mul_le_mul_of_nonneg_right w671688 (sq_nonneg sc.T⁻¹)]
  have w193018 : (L.length : ℝ) * (sc.T ^ 2)⁻¹ ≤ 2 * Θ := by
    have := mul_le_of_le_one_right hlen0 hy1
    linarith
  have w874173 : 100 * (Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ)) ≤ Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := by
    have w715732 : (100 : ℝ) ≤ Θ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_right w715732 (mul_nonneg w423507.le (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)))]
  have w122819 : Θ ≤ Θ * Real.sqrt (Fintype.card (Λ × Fin (m + 1)) : ℝ) := le_mul_of_one_le_right w423507.le hs1
  have hρ := mul_le_mul_of_nonneg_right H.w462804 (Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ))
  have hp : 0 < h / Θ ^ (4 * w809109 + 10) := div_pos (by linarith) (pow_pos w423507 _)
  have w687945 : 30 / (v924429 w809109 h Θ : ℝ) ≤ 30 * Θ ^ (4 * w809109 + 10) / h := by
    calc 30 / (v924429 w809109 h Θ : ℝ) ≤ 30 / (h / Θ ^ (4 * w809109 + 10)) := div_le_div_of_nonneg_left (by norm_num) hp F.w115822
      _ = 30 * Θ ^ (4 * w809109 + 10) / h := by rw [div_div_eq_mul_div]
  have hpT : Θ ^ (4 * w809109 + 11) / h ≤ sc.T⁻¹ ^ 2 := by
    have w264404 : Θ ^ (4 * w809109 + 11) ≤ sc.T := F.w241964 _ (by omega)
    calc Θ ^ (4 * w809109 + 11) / h ≤ sc.T / h := div_le_div_of_nonneg_right w264404 w767044
      _ ≤ sc.T / sc.T ^ 3 := div_le_div_of_nonneg_left w404670.le (pow_pos w404670 3) w828013
      _ = sc.T⁻¹ ^ 2 := by field_simp <;> ring
  have w923935 : Θ * (30 / (v924429 w809109 h Θ : ℝ)) ≤ sc.T⁻¹ / 10 ^ 9 := by
    have a1 := mul_le_mul_of_nonneg_left w687945 w423507.le
    have a2 : Θ * (30 * Θ ^ (4 * w809109 + 10) / h) = 30 * (Θ ^ (4 * w809109 + 11) / h) := by ring
    rw [a2] at a1
    linarith
  have w846707 : 0 ≤ 30 / (v924429 w809109 h Θ : ℝ) := by positivity
  have hNO := mul_le_mul_of_nonneg_right F.w880545 (show 0 ≤ 100 * (sc.T ^ 2)⁻¹ + 30 / (v924429 w809109 h Θ : ℝ) by positivity)
  have w820497 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 2 * (sc.T ^ 2)⁻¹ by positivity)
  have hcc : (c : ℝ) - c₁ ≥ 1 := by
    have h1 : c₁ ≤ ⌈c₁⌉₊ := Nat.le_ceil c₁
    have h2 : ((⌈c₁⌉₊ : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast (show ⌈c₁⌉₊ + 1 ≤ c by omega)
    linarith
  have hsplit : Θ ^ (-(c : ℝ)) = Θ ^ (-c₁) * Θ ^ (-((c : ℝ) - c₁)) := by
    rw [← Real.rpow_add w423507]
    congr 1
    ring
  have hB : Θ ^ (-((c : ℝ) - c₁)) ≤ 1 / 100 := by
    have := Real.rpow_le_rpow_of_exponent_le w650868 (show -((c : ℝ) - c₁) ≤ -1 by linarith)
    rw [Real.rpow_neg_one] at this
    linarith
  have hc0 : 0 ≤ Θ ^ (-c₁) := Real.rpow_nonneg w423507.le _
  have hε : ε ≤ Θ ^ (-c₁) / 100 := by
    have := H.w421817
    rw [hsplit] at this
    linarith [mul_le_mul_of_nonneg_left hB hc0]
  have hX1 : (1 : ℝ) ≤ (Θ ^ 4) ^ w809109 * Θ ^ 20 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ w650868)) (one_le_pow₀ w650868)
  have w578897 : (1 : ℝ) ≤ (w320304 w809109 Θ : ℝ) := le_trans hX1 F.w354613
  have w602379 : (w320304 w809109 Θ : ℝ) ≤ sc.T := by
    have e : (Θ ^ 4) ^ w809109 * Θ ^ 20 * Θ = Θ ^ (4 * w809109 + 21) := by ring
    have h1 : Θ ^ (4 * w809109 + 21) ≤ sc.T := F.w241964 _ (by omega)
    have h2 := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (by linarith : (0 : ℝ) ≤ (Θ ^ 4) ^ w809109 * Θ ^ 20)
    linarith [F.w470813]
  have w063005 : 0 ≤ Real.log (w320304 w809109 Θ : ℝ) := Real.log_nonneg w578897
  have w825944 : Real.log (w320304 w809109 Θ : ℝ) ≤ Real.log sc.T := Real.log_le_log (by linarith) w602379
  have hAU : (L.sum : ℝ) * (Real.log (w320304 w809109 Θ : ℝ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) ≤ Θ ^ 2 := by
    have p1 := mul_le_mul_of_nonneg_right F.w880545 (show 0 ≤ Real.log (w320304 w809109 Θ : ℝ) + 50 * Real.log sc.T by linarith)
    have p2 := mul_le_mul_of_nonneg_right hlen (show 0 ≤ 10 * Real.log sc.T by linarith)
    have w042049 := mul_le_mul_of_nonneg_left w825944 w423507.le
    have w182631 := mul_le_mul_of_nonneg_left w180663 w423507.le
    linarith
  have h5 : Θ ^ 5 ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ 10000 ≤ sc.T := F.w241964 10000 (by omega)
    have h2 := Real.rpow_le_rpow (pow_nonneg w423507.le _) h1 (show (0 : ℝ) ≤ 1 / 2000 by norm_num)
    have h3 : (Θ ^ 10000) ^ (1 / 2000 : ℝ) = Θ ^ 5 := by
      rw [← Real.rpow_natCast Θ 10000, ← Real.rpow_mul w423507.le, ← Real.rpow_natCast Θ 5]
      norm_num
    rwa [h3] at h2
  have w150177 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg w404670.le _
  have w223190 : 40 * Θ ^ 4 ≤ Θ ^ 5 := by
    linarith [mul_le_mul_of_nonneg_left (show (40 : ℝ) ≤ Θ by linarith) (pow_nonneg w423507.le 4)]
  have w500862 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ w650868 (by norm_num)
  have w937236 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ w650868 (show 1 ≤ 4 by norm_num)
  have w511307 : 2 * Θ ^ 2 ≤ Θ ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ Θ by linarith) (sq_nonneg Θ)]
  have w946297 : 6 * Θ ≤ Θ ^ 2 := by linarith
  have w852462 : 0 ≤ Θ ^ 3 := pow_nonneg w423507.le 3
  have hU := H.w883062
  have w231445 := mul_le_mul_of_nonneg_left w667311 (show (0 : ℝ) ≤ Θ + 2 by linarith)
  have w852979 : ((70 : ℝ) + w809109) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 70 + w809109 ≤ c by omega)) w565757) F.w063906
  have w004327 : ((w229224 : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show w229224 + 30 ≤ c by omega)) w565757) F.w063906
  have w938736 : ((cS : ℝ) + 30) * Real.log sc.T ≤ 3 * Θ :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (show cS + 30 ≤ c by omega)) w565757) F.w063906
  have hlo := H.lo_le
  have w971163 : 0 ≤ lo := le_trans H.w407971 H.w350735
  have w116903 : 0 ≤ o₁ sc := by
    unfold o₁ w648824.v670591
    exact Real.rpow_nonneg w404670.le _
  have hG : 2 * (w320304 w809109 Θ : ℝ) * w494796 sc G (w320304 w809109 Θ) ≤ 2 ^ G := by
    have w532320 : (0 : ℝ) < (w320304 w809109 Θ : ℝ) := by linarith
    calc 2 * (w320304 w809109 Θ : ℝ) * w494796 sc G (w320304 w809109 Θ) ≤ 2 * (w320304 w809109 Θ : ℝ) * (2 ^ G / (2 * (w320304 w809109 Θ : ℝ))) :=
          mul_le_mul_of_nonneg_left (by unfold w494796; exact min_le_left _ _) (by positivity)
      _ = 2 ^ G := by field_simp
  refine ⟨hG, ?_, ?_, ?_, ?_, ?_, hD0, ⟨hK0, w966046, w671926, hy0, by positivity, by positivity, ?_, w116903,
    by linarith, by linarith, ?_, ?_⟩, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · exact add_nonneg (mul_nonneg (pow_nonneg (pow_nonneg w423507.le 4) w809109)
      (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg F.w890138.le _)) (Real.sqrt_nonneg _)))
      (mul_nonneg (by norm_num) w116903)
  · have := mul_nonneg (show (0 : ℝ) ≤ 70 + w809109 by positivity) w565757
    have := pow_nonneg w423507.le 4
    linarith
  · have := mul_nonneg (show (0 : ℝ) ≤ w229224 + 30 by positivity) w565757
    linarith
  · linarith [mul_nonneg w767044 w646646]
  · intro s hs
    have hq : Real.log (2 ^ e' s) ≤ Θ := by
      rw [Real.log_pow]
      have := F.w938900 s hs
      have := mul_le_mul_of_nonneg_left w667311 (Nat.cast_nonneg (e' s) : (0 : ℝ) ≤ e' s)
      linarith
    linarith
  · linarith

end w920300.w771498.w361931
