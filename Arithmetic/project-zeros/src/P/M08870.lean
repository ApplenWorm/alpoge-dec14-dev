module

public import P.M79877

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w017958.w119176

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w380340 {x a η ℓ : ℝ} {N₁ m₁ : ℕ} (hx : 1 ≤ x) (ha : 0 ≤ a) (hN : x ^ (2 * (a + 30)) ≤ N₁)
    (hm : (m₁ : ℝ) ≤ ℓ * x ^ (a + 30) + 1) (hℓ : 1 ≤ ℓ) (w113729 : (N₁ : ℝ) * m₁ * η = ℓ) :
    (Real.sqrt N₁)⁻¹ * (Real.sqrt (N₁ * η))⁻¹ ≤ Real.sqrt 2 * x ^ (-(a + 30) / 2) ∧ (Real.sqrt N₁)⁻¹ ≤ 1 := by
  have hx0 : 0 ≤ x := by linarith
  set u := x ^ (a + 30) with hu
  have hu1 : 1 ≤ u := Real.one_le_rpow hx (by linarith)
  have hN' : u ^ 2 ≤ N₁ := by
    have h2 : x ^ (2 * (a + 30)) = u ^ 2 := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      ring_nf
    rwa [h2] at hN
  have hN1 : (1 : ℝ) ≤ N₁ := le_trans (by nlinarith) hN'
  have hm0 : (0 : ℝ) < m₁ := by
    rcases Nat.eq_zero_or_pos m₁ with h | h
    · rw [h] at w113729
      simp at w113729
      linarith
    · exact_mod_cast h
  have w543778 : 1 / (2 * u) ≤ N₁ * η := by
    have h1 : (N₁ : ℝ) * η = ℓ / m₁ := by
      rw [eq_div_iff hm0.ne']
      linarith [w113729]
    rw [h1, div_le_div_iff₀ (by positivity) hm0]
    nlinarith
  have w036682 : u / 2 ≤ N₁ * (N₁ * η) := by
    have h3 : (N₁ : ℝ) * (1 / (2 * u)) ≤ N₁ * (N₁ * η) := mul_le_mul_of_nonneg_left w543778 (by linarith)
    have h2 : u / 2 ≤ N₁ * (1 / (2 * u)) := by
      rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    linarith
  have w965573 : 0 ≤ (N₁ : ℝ) * η := le_trans (by positivity) w543778
  refine ⟨?_, ?_⟩
  · rw [← mul_inv, ← Real.sqrt_mul (by linarith)]
    have hs : x ^ (-(a + 30) / 2) = (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_eq_rpow, hu, ← Real.rpow_mul hx0, ← Real.rpow_neg hx0]
      ring_nf
    rw [hs]
    have h4 : (Real.sqrt (N₁ * (N₁ * η)))⁻¹ ≤ (Real.sqrt (u / 2))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt w036682)
    have h5 : (Real.sqrt (u / 2))⁻¹ = Real.sqrt 2 * (Real.sqrt u)⁻¹ := by
      rw [Real.sqrt_div' u (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_eq_mul_inv]
    linarith
  · rw [inv_le_one₀ (Real.sqrt_pos.2 (by linarith))]
    exact Real.one_le_sqrt.2 hN1

theorem w369157 (E : w541013 L) {a₀ q₀ : ℝ} (hβ : E.g.β = a₀ / q₀ ^ 3) (ha₀ : 0 < a₀) (hq₀ : 0 < q₀)
    {j : ℕ} (h : E.w368455 (j + 1) ≤ 2 * a₀) :
    (j : ℝ) + 1 ≤ Real.log (2 * q₀ ^ 3) / (E.N₁ * E.g.η) := by
  have hN : (0 : ℝ) < E.N₁ * E.g.η := mul_pos (by have := E.w477225; positivity) E.g.w890138
  rw [le_div_iff₀ hN]
  unfold w541013.w368455 at h
  rw [hβ] at h
  have hq3 : 0 < q₀ ^ 3 := by positivity
  have he : Real.exp (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η) ≤ 2 * q₀ ^ 3 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hq3] at h
    nlinarith [Real.exp_pos (((j + 1 : ℕ) : ℝ) * E.N₁ * E.g.η)]
  have := (Real.le_log_iff_exp_le (by positivity)).2 he
  push_cast at this
  linarith

theorem w141350 {x e q₀ : ℝ} (hx : 1 ≤ x) (w094685 : 1 ≤ q₀) (hq : q₀ ≤ 2 * x ^ e) :
    Real.log (2 * q₀ ^ 3) ≤ 3 + 3 * e * Real.log x := by
  have hx0 : 0 < x := by linarith
  have h1 : Real.log q₀ ≤ Real.log 2 + e * Real.log x := by
    have := Real.log_le_log (by linarith) hq
    rwa [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 e).ne', Real.log_rpow hx0] at this
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  have h2 := Real.log_two_lt_d9
  push_cast
  nlinarith

theorem w841050 {iN cN Sf Pm d J sF L₀ Λ F X s w802580 w153377 w226739 w413276 B : ℝ} (w999028 : 0 ≤ iN) (w133564 : 0 < cN)
    (w430589 : Sf ≤ d * J * sF) (w513829 : J = L₀ / (cN * cN)) (hQ : iN * cN⁻¹ ≤ w413276) (hd : 0 ≤ d) (w440636 : 0 ≤ L₀)
    (w706792 : L₀ ≤ Λ) (w492318 : 0 ≤ sF) (hsF : sF ≤ F) (hF : F ≤ X) (w022361 : Pm = F * s * w802580) (hs0 : 0 ≤ s)
    (hs : s ≤ w226739) (w702395 : 0 ≤ w802580) (w221092 : w802580 ≤ w153377) (hfin : X ^ 2 * w153377 * d * Λ * w413276 ≤ B) :
    iN * (Sf * (cN * Pm)) ≤ w226739 * B := by
  have hF0 : 0 ≤ F := w492318.trans hsF
  have w966046 : 0 ≤ X := hF0.trans hF
  have w497236 : 0 ≤ w226739 := hs0.trans hs
  have w195586 : 0 ≤ w153377 := w702395.trans w221092
  have w307765 : 0 ≤ w413276 := le_trans (mul_nonneg w999028 (inv_nonneg.2 w133564.le)) hQ
  have hP0 : 0 ≤ Pm := by rw [w022361]; exact mul_nonneg (mul_nonneg hF0 hs0) w702395
  have h1 : iN * (Sf * (cN * Pm)) ≤ iN * (d * J * sF * (cN * Pm)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w430589 (mul_nonneg w133564.le hP0)) w999028
  have h2 : iN * (d * J * sF * (cN * Pm)) = (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := by
    rw [w513829]
    field_simp
  have h3 : sF * Pm ≤ X ^ 2 * w226739 * w153377 := by
    rw [w022361]
    have h4 : F * s * w802580 ≤ F * w226739 * w153377 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hF0) w221092 w702395 (mul_nonneg hF0 w497236)
    have h5 : sF * (F * s * w802580) ≤ F * (F * w226739 * w153377) :=
      mul_le_mul hsF h4 (mul_nonneg (mul_nonneg hF0 hs0) w702395) hF0
    have w911673 : F * (F * w226739 * w153377) ≤ X * (X * w226739 * w153377) :=
      mul_le_mul hF (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hF w497236) w195586)
        (mul_nonneg (mul_nonneg hF0 w497236) w195586) w966046
    nlinarith
  have h7 : (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) ≤ w413276 * (d * Λ * (X ^ 2 * w226739 * w153377)) :=
    mul_le_mul hQ (mul_le_mul (mul_le_mul_of_nonneg_left w706792 hd) h3 (mul_nonneg w492318 hP0)
      (mul_nonneg hd (w440636.trans w706792))) (mul_nonneg (mul_nonneg hd w440636) (mul_nonneg w492318 hP0)) w307765
  have w376869 : w413276 * (d * Λ * (X ^ 2 * w226739 * w153377)) = w226739 * (X ^ 2 * w153377 * d * Λ * w413276) := by ring
  calc iN * (Sf * (cN * Pm)) ≤ (iN * cN⁻¹) * (d * L₀ * (sF * Pm)) := h1.trans h2.le
    _ ≤ w226739 * (X ^ 2 * w153377 * d * Λ * w413276) := h7.trans w376869.le
    _ ≤ w226739 * B := mul_le_mul_of_nonneg_left hfin w497236

theorem w388113 {iN w151872 d w646443 T Z y Pm F X s w802580 w153377 w226739 B : ℝ} (w765622 : 0 ≤ iN) (w999028 : iN ≤ 1) (w193650 : 0 ≤ w151872)
    (w906234 : w151872 ≤ Z) (hd : 0 ≤ d) (w935293 : 0 ≤ w646443) (w344882 : w646443 ≤ Z) (w081952 : 1 ≤ Z) (hT : Z ^ 3 ≤ T) (hy : Z⁻¹ ≤ y)
    (w022361 : Pm = F * s * w802580) (hF0 : 0 ≤ F) (hF : F ≤ X) (hs0 : 0 ≤ s) (hs : s ≤ w226739) (w702395 : 0 ≤ w802580)
    (w221092 : w802580 ≤ w153377) (hfin : X * w153377 * d * y ≤ B) :
    iN * (w151872 * (d * (w646443 * (T⁻¹ * Pm)))) ≤ w226739 * B := by
  have w019127 : 0 < Z := by linarith
  have w404670 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have w497236 : 0 ≤ w226739 := hs0.trans hs
  have w195586 : 0 ≤ w153377 := w702395.trans w221092
  have hP0 : 0 ≤ Pm := by rw [w022361]; exact mul_nonneg (mul_nonneg hF0 hs0) w702395
  have w022361 : Pm ≤ X * w226739 * w153377 := by
    rw [w022361]
    exact mul_le_mul (mul_le_mul hF hs hs0 (hF0.trans hF)) w221092 w702395 (mul_nonneg (hF0.trans hF) w497236)
  have hZT : Z * Z * T⁻¹ ≤ Z⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ w404670, inv_mul_eq_div, le_div_iff₀ w019127]
    nlinarith
  have hy0 : 0 ≤ y := le_trans (inv_nonneg.2 w019127.le) hy
  have w348468 : 0 ≤ T⁻¹ := inv_nonneg.2 w404670.le
  have h1 : iN * (w151872 * (d * (w646443 * (T⁻¹ * Pm)))) ≤ 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) :=
    mul_le_mul w999028 (mul_le_mul w906234 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right w344882
      (mul_nonneg w348468 hP0)) hd) (mul_nonneg hd (mul_nonneg w935293 (mul_nonneg w348468 hP0))) w019127.le)
      (mul_nonneg w193650 (mul_nonneg hd (mul_nonneg w935293 (mul_nonneg w348468 hP0)))) zero_le_one
  have h2 : 1 * (Z * (d * (Z * (T⁻¹ * Pm)))) = (Z * Z * T⁻¹) * (d * Pm) := by ring
  have h3 : (Z * Z * T⁻¹) * (d * Pm) ≤ y * (d * (X * w226739 * w153377)) :=
    mul_le_mul (hZT.trans hy) (mul_le_mul_of_nonneg_left w022361 hd) (mul_nonneg hd hP0) hy0
  have h4 : y * (d * (X * w226739 * w153377)) = w226739 * (X * w153377 * d * y) := by ring
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := h3
    _ = _ := h4
    _ ≤ w226739 * B := mul_le_mul_of_nonneg_left hfin w497236

end w920300.w017958.w119176

end
