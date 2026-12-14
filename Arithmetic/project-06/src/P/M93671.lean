import P.M75211

noncomputable section
namespace w439130.w906888.w042895.v999155
open NumberField Module w439130.v896959 w439130.w906888

private lemma w546980 {q r : ℕ} (hr : 2 ≤ r) :
    (q : ℝ) ^ 2 + 6 * q + 2 * (r : ℝ) ^ 4 + 4 * r + 14 ≤ 27 * ((q : ℝ) + r) ^ 5 := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  set s : ℝ := (q : ℝ) + r with hs
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have h1 : s ≤ s ^ 5 := by simpa using pow_le_pow_right₀ hs1 (show 1 ≤ 5 by norm_num)
  have h2 : s ^ 2 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h4 : s ^ 4 ≤ s ^ 5 := pow_le_pow_right₀ hs1 (by norm_num)
  have h0 : 1 ≤ s ^ 5 := one_le_pow₀ hs1
  have w423175 : (q : ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hq (by linarith) 2
  have w807921 : (r : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  linarith

private lemma w668972 {q r : ℕ} (hr : 2 ≤ r) {H ℓ L Λ : ℝ} (hH : 0 ≤ H) (hΛ : 1 ≤ Λ)
    (hℓ : ℓ ≤ 2 * Λ) (hL : L ≤ Λ * (2 + Real.log (q + 1))) :
    H + Real.log (q + 1) + ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ + q * L + L ≤
      100 * ((q : ℝ) + r) ^ 5 * (H + Λ) := by
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have w463900 : Real.log (q + 1) ≤ q := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < q + 1 by linarith)
    linarith
  have h1 : ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * ℓ ≤ ((q : ℝ) + (r : ℝ) ^ 4 + 2 * r + 6) * (2 * Λ) :=
    mul_le_mul_of_nonneg_left hℓ (by positivity)
  have h2 : ((q : ℝ) + 1) * L ≤ ((q : ℝ) + 1) * (Λ * (2 + q)) :=
    mul_le_mul_of_nonneg_left (hL.trans (mul_le_mul_of_nonneg_left (by linarith) (by linarith))) (by linarith)
  have h3 : (q : ℝ) ≤ q * Λ := le_mul_of_one_le_right hq hΛ
  have h4 := mul_le_mul_of_nonneg_left (w546980 (q := q) hr) (show 0 ≤ Λ by linarith)
  have hp : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have h5 : H ≤ ((q : ℝ) + r) ^ 5 * H := le_mul_of_one_le_left hH hp
  have w911673 : 0 ≤ ((q : ℝ) + r) ^ 5 * Λ := by positivity
  nlinarith

theorem w645464 (hC : w495716) (hL : w226634) : w564528 := by
  intro F _ _ q r K G H h N j z s₀ n₀ M hr hH w638113 R
  obtain ⟨hD, hμ, w726492, hΛ, w549564⟩ := hC F
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hℓ : 0 ≤ w422681 F := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log ((q : ℝ) + 1) := Real.log_nonneg (by linarith)
  have w262360 : 0 ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := Real.log_nonneg (by linarith)
  have w257914 : Real.log ((finrank ℚ F : ℝ) + q + 1) ≤ Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) :=
    Real.log_le_log (by linarith) (by linarith)
  have w243070 : Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) ≤ w717789 F * (2 + Real.log ((q : ℝ) + 1)) := by
    have w110546 : 0 ≤ 1 + Real.log (finrank ℚ F) := by linarith [Real.log_natCast_nonneg (finrank ℚ F)]
    have w495113 : 1 + Real.log (finrank ℚ F) ≤ w717789 F := by
      unfold w717789
      linarith
    exact (w549564 q).trans (mul_le_mul_of_nonneg_right w495113 (by linarith))
  have hE := w668972 hr hH hΛ w726492 w243070
  have ho : w202772 q r F H = 100 * ((q : ℝ) + r) ^ 5 * (H + w717789 F) := rfl
  rw [← ho] at hE
  have w824471 : 0 ≤ (q : ℝ) * w422681 F := mul_nonneg hq hℓ
  have w570431 : 0 ≤ (r : ℝ) * w422681 F := mul_nonneg (by linarith) hℓ
  have w551351 : 0 ≤ (r : ℝ) ^ 4 * w422681 F := mul_nonneg (by positivity) hℓ
  have w017274 : 0 ≤ (q : ℝ) * Real.log (2 * ((finrank ℚ F : ℝ) + q + 1)) := mul_nonneg hq w262360
  have w116903 : 0 ≤ w202772 q r F H := by linarith
  have w767044 : 0 ≤ h := w116903.trans w638113
  have w348626 : 0 ≤ (q : ℝ) * h := mul_nonneg hq w767044
  have w884245 : 0 ≤ (q : ℝ) * w202772 q r F H := mul_nonneg hq w116903
  have w515419 : 0 ≤ (K : ℝ) * h := mul_nonneg hK w767044
  have w138854 : 0 ≤ (K : ℝ) * w202772 q r F H := mul_nonneg hK w116903
  obtain ⟨w671926, w797287, -⟩ := hL F (w784471 j G z) (w784471 j G z) R.w582849 R.w582849
  have hY := R.value
  obtain ⟨hs₀, hn₀, hM⟩ := R.const
  obtain ⟨ha, hb, hna⟩ := R.point
  obtain ⟨hβ, hy⟩ := R.unit
  obtain ⟨h4, h5, w911673, w376869, w004267, hu⟩ := R.sizes
  have hφ := R.w898368
  have w795875 : w168457 (z (.inl 2)) ≤ r * w168457 (z (.inl 2)) :=
    le_mul_of_one_le_left (w779849 _) (by linarith)
  have w820797 : w168457 (z (.inl 0)) ≤ h + w202772 q r F H := by linarith
  have w930635 : (K : ℝ) * w168457 (z (.inl 0)) ≤ K * (h + w202772 q r F H) := mul_le_mul_of_nonneg_left w820797 hK
  have w828628 : h - w202772 q r F H ≤ w370835 (z (.inl 0)) := by linarith
  have w379275 : (K : ℝ) * (h - w202772 q r F H) ≤ K * w370835 (z (.inl 0)) := mul_le_mul_of_nonneg_left w828628 hK
  have w672275 : (r : ℝ) * w168457 s₀ ≤ r * (2 * w422681 F) := mul_le_mul_of_nonneg_left hs₀ (by linarith)
  have w277002 : w168457 (z (.inl 0)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w747348 : w168457 (z (.inl 1)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w583709 : w168457 (z (.inl 2)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w462446 : w168457 (z (.inl 3)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w331617 : w168457 (z (.inl 7)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w810668 : w168457 (z (.inl 4)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w623347 : w168457 (z (.inl 5)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w355749 : w168457 (z (.inl 6)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w709898 : w168457 (z (.inl 8)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  have w069654 : w168457 (z (.inl 9)) ≤ (K + q + 1) * (h + w202772 q r F H) := by linarith
  refine ⟨R.rel, R.lead, R.ne, ⟨by linarith, by linarith, by linarith, fun i => by linarith [R.coeff i]⟩,
    ⟨w671926, by linarith⟩, ⟨w820797, by linarith, w828628⟩, ⟨by linarith, by linarith⟩, by linarith [R.w464261], ?_⟩
  rintro (i | i)
  · fin_cases i
    exacts [w277002, w747348, w583709, w462446, w810668, w623347, w355749, w331617, w709898, w069654]
  · linarith [hu i]

end w439130.w906888.w042895.v999155
