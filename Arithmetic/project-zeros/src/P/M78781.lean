module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.Base.w652680.w338347

theorem w479346 {Θ T : ℝ} {c k p : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ c ≤ T) (hk : 0 < k) (hp : k * p ≤ c) :
    Θ ^ p ≤ T ^ ((k : ℝ)⁻¹) := by
  have h0 : 0 ≤ Θ ^ p := pow_nonneg (by linarith) _
  have h1 : (Θ ^ p) ^ k ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by rw [Nat.mul_comm]; exact hp)).trans hT
  calc Θ ^ p = ((Θ ^ p) ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by omega)).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg h0 _) h1 (by positivity)

theorem w072306 {T : ℝ} (hT : 0 < T) (hs : (100 : ℝ) ^ 10 ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹)) :
    30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) / 20 := by
  have hsq : T ^ (1 / 1000 : ℝ) = (T ^ (((2000 : ℕ) : ℝ)⁻¹)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]; norm_num
  have hl : Real.log T ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) / ((2000 : ℕ) : ℝ)⁻¹ :=
    Real.log_le_rpow_div hT.le (by norm_num)
  have hs0 : (0 : ℝ) ≤ T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hT.le _
  rw [hsq]
  generalize T ^ (((2000 : ℕ) : ℝ)⁻¹) = s at hl hs0 hs
  rw [div_inv_eq_mul] at hl
  norm_num at hl
  nlinarith [mul_le_mul_of_nonneg_right hs hs0]

theorem w348064 {T Θ A : ℝ} (hT : 0 < T) (hΘ : 100 ≤ Θ)
    (hp : Θ ^ (⌈A⌉₊ + 1) ≤ T ^ (((19683 : ℕ) : ℝ)⁻¹)) : T ^ (-((1 / 3 : ℝ) ^ 9)) ≤ Θ ^ (-A) / 100 := by
  have w423507 : 0 < Θ := by linarith
  have w650868 : 1 ≤ Θ := by linarith
  have hA : Θ ^ (A + 1) ≤ Θ ^ (⌈A⌉₊ + 1) := by
    rw [← Real.rpow_natCast]; apply Real.rpow_le_rpow_of_exponent_le w650868; push_cast; linarith [Nat.le_ceil A]
  have e1 : T ^ (((19683 : ℕ) : ℝ)⁻¹) = T ^ ((1 / 3 : ℝ) ^ 9) := by norm_num
  have e2 : (Θ ^ (A + 1))⁻¹ ≤ Θ ^ (-A) / 100 := by
    rw [Real.rpow_add w423507, Real.rpow_one, Real.rpow_neg w423507.le, mul_inv]
    have hpa : (0 : ℝ) < (Θ ^ A)⁻¹ := inv_pos.mpr (Real.rpow_pos_of_pos w423507 _)
    have hti : Θ⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ w423507 (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_left hti hpa.le
    linarith
  rw [Real.rpow_neg hT.le]
  refine le_trans ?_ e2
  exact inv_anti₀ (Real.rpow_pos_of_pos w423507 _) (by rw [← e1]; exact hA.trans hp)

theorem w366656 {w775528 : ℕ} {Θ A : ℝ} (hΘ : 100 ≤ Θ) (w553929 : (w775528 : ℝ) ≤ Θ) :
    (w775528 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := by
  have w423507 : 0 < Θ := by linarith
  have e : Θ ^ (-(A + 2)) = Θ ^ (-A) / Θ ^ 2 := by
    rw [show -(A + 2) = -A - 2 by ring, Real.rpow_sub w423507, Real.rpow_two]
  rw [e]
  have hpos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos w423507 _
  have w715732 : (w775528 : ℝ) * 100 ≤ Θ ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) w775528]
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_le_mul_of_nonneg_left w715732 hpos.le]

theorem w470399 {w151962 n κ w625294 : ℕ} {ϖ h Θ T : ℝ} (hΘ : 100 ≤ Θ) (w629476 : (w151962 : ℝ) ≤ Θ) (w075696 : (n : ℝ) ≤ Θ)
    (w263410 : (κ : ℝ) ≤ Θ) (w083973 : 1 ≤ (κ : ℝ) * n) (w271105 : 1 ≤ (w625294 : ℝ)) (w587115 : Real.log w625294 ≤ Θ)
    (w845218 : 0 ≤ ϖ) (hϖ : ϖ ≤ h) (hT : Θ ^ 10 ≤ T) :
    0 ≤ (w151962 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n))) ∧
      (w151962 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n))) ≤ h * T / 4 := by
  have w650868 : 1 ≤ Θ := by linarith
  have w343743 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg w083973
  have w248166 : 0 ≤ Real.log (w625294 : ℝ) := Real.log_nonneg w271105
  have w597835 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < κ * n by linarith)
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul w263410 w075696 (by positivity) (by linarith)
    nlinarith
  have w262360 : 0 ≤ Real.log (w625294 : ℝ) + (w151962 : ℝ) * n + w151962 * Real.log ((κ : ℝ) * n) :=
    add_nonneg (add_nonneg w248166 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) w343743)
  have hL : Real.log (w625294 : ℝ) + (w151962 : ℝ) * n + w151962 * Real.log ((κ : ℝ) * n) ≤ 3 * Θ ^ 3 := by
    have a1 : (w151962 : ℝ) * n ≤ Θ * Θ := mul_le_mul w629476 w075696 (by positivity) (by linarith)
    have a2 : (w151962 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul w629476 w597835 w343743 (by linarith)
    have w747348 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
    have w583709 : Θ ≤ Θ ^ 2 := by nlinarith
    nlinarith
  refine ⟨mul_nonneg (by positivity) (mul_nonneg (by positivity) w262360), ?_⟩
  have hn2 : (n : ℝ) + 1 ≤ 2 * Θ := by linarith
  have e1 : (w151962 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n)))
      ≤ Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) := by
    have w423507 : 0 ≤ Θ := by linarith
    have w767044 : 0 ≤ h := le_trans w845218 hϖ
    gcongr
  have w777271 : (24 : ℝ) ≤ Θ ^ 2 := by nlinarith
  have e2 : 24 * Θ ^ 8 ≤ T := by
    have w754179 : Θ ^ 2 * Θ ^ 8 = Θ ^ 10 := by ring
    nlinarith [mul_le_mul_of_nonneg_right w777271 (show (0 : ℝ) ≤ Θ ^ 8 by positivity)]
  have w694113 : Θ * h * Θ ^ 2 * (Θ * (2 * Θ) * (3 * Θ ^ 3)) = h * (6 * Θ ^ 8) := by ring
  have w033666 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ h by linarith)
  linarith

theorem w783140 {w151962 n κ w625294 : ℕ} {ϖ h w351293 t₁ t₂ t₃ t₄ : ℝ} (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ))
    (w271105 : 1 ≤ (w625294 : ℝ)) (hh : 1 ≤ h) (hϖ : ϖ ≤ h)
    (h₁ : 0 ≤ t₁) (h₁' : t₁ * 100 ≤ h) (h₂ : 0 ≤ t₂) (h₂' : t₂ * 100 ≤ h) (h₃ : 0 ≤ t₃)
    (h₃' : t₃ * 100 ≤ h) (h₄ : 0 ≤ t₄) (w565975 : t₄ * 100 ≤ h) (w524708 : (w151962 : ℝ) * (w151962 + 1) + 1 ≤ w351293) :
    5 * ((5 * (n : ℝ))⁻¹ * ((w151962 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n))) + t₁)
        + t₂) + t₃ + t₄
      ≤ w351293 * h * (κ * (n + 1)) * n * (Real.log w625294 + n + Real.log (κ * n)) := by
  have w143865 : (n : ℝ) ≠ 0 := by linarith
  have w083973 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have w343743 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg w083973
  have w248166 : 0 ≤ Real.log (w625294 : ℝ) := Real.log_nonneg w271105
  have hB1 : 1 ≤ Real.log (w625294 : ℝ) + n + Real.log ((κ : ℝ) * n) := by linarith
  have w903186 : (1 : ℝ) ≤ κ * (n + 1) := one_le_mul_of_one_le_of_one_le hκ (by linarith)
  have w146387 : (1 : ℝ) ≤ κ * (n + 1) * n * (Real.log w625294 + n + Real.log (κ * n)) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w903186 hn) hB1
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = h * (κ * (n + 1)) * n * (Real.log w625294 + n + Real.log (κ * n)) := ⟨_, rfl⟩
  have w627885 : h ≤ P := by
    have := mul_le_mul_of_nonneg_left w146387 (show (0 : ℝ) ≤ h by linarith)
    rw [hP]; linarith
  have w493937 : Real.log (w625294 : ℝ) + w151962 * n + w151962 * Real.log ((κ : ℝ) * n)
      ≤ (w151962 + 1) * (Real.log w625294 + n + Real.log (κ * n)) := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) w151962) w248166]
  have e1 : 5 * ((5 * (n : ℝ))⁻¹ * ((w151962 : ℝ) * ϖ * n ^ 2 * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n)))
        + t₁) + t₂) + t₃ + t₄
      = (w151962 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n)))
        + ((n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄) := by
    field_simp
    ring
  rw [e1]
  have e2 : (w151962 : ℝ) * ϖ * n * (κ * (n + 1) * (Real.log w625294 + w151962 * n + w151962 * Real.log (κ * n)))
      ≤ w151962 * (w151962 + 1) * P := by
    have w262360 : 0 ≤ Real.log (w625294 : ℝ) + (w151962 : ℝ) * n + w151962 * Real.log ((κ : ℝ) * n) :=
      add_nonneg (add_nonneg w248166 (by positivity)) (mul_nonneg (Nat.cast_nonneg _) w343743)
    calc _ ≤ (w151962 : ℝ) * h * n * (κ * (n + 1) * ((w151962 + 1) * (Real.log w625294 + n + Real.log (κ * n)))) := by
          gcongr
      _ = _ := by rw [hP]; ring
  have w893269 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hn
  have w694113 : (n : ℝ)⁻¹ * t₁ + 5 * t₂ + t₃ + t₄ ≤ P := by
    have := mul_le_of_le_one_left h₁ w893269
    linarith
  have hP0 : 0 ≤ P := by linarith
  calc _ ≤ w151962 * (w151962 + 1) * P + P := add_le_add e2 w694113
    _ = ((w151962 : ℝ) * (w151962 + 1) + 1) * P := by ring
    _ ≤ w351293 * P := mul_le_mul_of_nonneg_right w524708 hP0
    _ = _ := by rw [hP]; ring

theorem w678047 {w825489 n κ w625294 : ℕ} {Θ S : ℝ} (hΘ : 100 ≤ Θ) (hC : (w825489 : ℝ) + 1 ≤ Θ) (w075696 : (n : ℝ) ≤ Θ)
    (w263410 : (κ : ℝ) ≤ Θ) (hn : 1 ≤ (n : ℝ)) (hκ : 1 ≤ (κ : ℝ)) (w271105 : 1 ≤ (w625294 : ℝ)) (w587115 : Real.log w625294 ≤ Θ)
    (hS : Θ ^ 6 ≤ S) :
    (κ * (n + 1) : ℝ) * Real.log (2 * ((w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489) + 1) ≤ S := by
  have w650868 : 1 ≤ Θ := by linarith
  have w083973 : 1 ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hκ hn
  have w330941 : (0 : ℝ) < w625294 := by linarith
  have w819175 : (0 : ℝ) < (w825489 : ℝ) + 1 := by positivity
  have w505607 : (0 : ℝ) < (κ : ℝ) * n := by linarith
  have hB' : (w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489 ≤ (w625294 : ℝ) * ((w825489 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ w825489 := by
    gcongr; linarith
  have w069161 : 1 ≤ (w625294 : ℝ) * ((w825489 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ w825489 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le w271105 (one_le_pow₀ (by linarith)))
      (one_le_pow₀ w083973)
  have hB0 : 0 ≤ (w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489 := by positivity
  have w502370 : Real.log (2 * ((w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489) + 1)
      ≤ Real.log (3 * ((w625294 : ℝ) * ((w825489 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ w825489)) :=
    Real.log_le_log (by linarith) (by linarith)
  have w203211 : Real.log (3 * ((w625294 : ℝ) * ((w825489 : ℝ) + 1) ^ n * ((κ : ℝ) * n) ^ w825489))
      = Real.log 3 + Real.log w625294 + n * Real.log ((w825489 : ℝ) + 1) + w825489 * Real.log ((κ : ℝ) * n) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul w330941.ne' (by positivity), Real.log_pow, Real.log_pow]
    ring
  rw [w203211] at w502370
  have w166225 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  have w013515 : Real.log ((w825489 : ℝ) + 1) ≤ Θ := by
    have := Real.log_le_sub_one_of_pos w819175; linarith
  have w079753 : Real.log ((κ : ℝ) * n) ≤ Θ ^ 2 := by
    have := Real.log_le_sub_one_of_pos w505607
    have : (κ : ℝ) * n ≤ Θ * Θ := mul_le_mul w263410 w075696 (by positivity) (by linarith)
    nlinarith
  have w466987 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg w083973
  have a1 : (n : ℝ) * Real.log ((w825489 : ℝ) + 1) ≤ Θ * Θ :=
    mul_le_mul w075696 w013515 (Real.log_nonneg (by linarith)) (by linarith)
  have a2 : (w825489 : ℝ) * Real.log ((κ : ℝ) * n) ≤ Θ * Θ ^ 2 := mul_le_mul (by linarith) w079753 w466987 (by linarith)
  have w747348 : Θ ≤ Θ ^ 2 := by nlinarith
  have w583709 : Θ ^ 2 ≤ Θ ^ 3 := pow_le_pow_right₀ w650868 (by norm_num)
  have hsum : Real.log (2 * ((w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489) + 1) ≤ 4 * Θ ^ 3 := by nlinarith
  have hd : (κ * (n + 1) : ℝ) ≤ 2 * Θ ^ 2 := by nlinarith
  have w308160 : 0 ≤ Real.log (2 * ((w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489) + 1) := Real.log_nonneg (by linarith)
  have w376869 := mul_le_mul_of_nonneg_left (show (8 : ℝ) ≤ Θ by linarith) (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 5)
  calc (κ * (n + 1) : ℝ) * Real.log (2 * ((w625294 : ℝ) * (w825489 : ℝ) ^ n * ((κ : ℝ) * n) ^ w825489) + 1)
      ≤ (2 * Θ ^ 2) * (4 * Θ ^ 3) := mul_le_mul hd hsum w308160 (by positivity)
    _ ≤ Θ ^ 6 := by nlinarith
    _ ≤ S := hS

end w920300.Base.w652680.w338347
