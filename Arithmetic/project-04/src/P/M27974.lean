import P.M10717

namespace w387988.w875162

open w351061 Real Module

namespace w831160

private lemma w324144 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private lemma w533981 {p D d : ℕ} {h : ℝ} (hp : 1 ≤ p) (hd : 1 ≤ d) (hD : D ≤ 4320 * d)
    (hh : 0 ≤ h) (hs : (p : ℝ) ≤ v563462 D h p ^ 30) : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + h) ^ 120 := by
  set x : ℝ := (d : ℝ) + h with w099048
  have w110546 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx1 : 1 ≤ x := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  set q : ℝ := (p : ℝ) ^ ((1 : ℝ) / 60) with w072005
  have w190203 : 0 ≤ q := Real.rpow_nonneg (by linarith) _
  have w094685 : 1 ≤ q := Real.one_le_rpow hp1 (by norm_num)
  have w477903 : q ^ 60 = (p : ℝ) := by
    rw [w072005, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have w800614 : Real.log p = 60 * Real.log q := by
    rw [← w477903, Real.log_pow]
    norm_num
  have w142431 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w823810 : 0 ≤ Real.log p := Real.log_nonneg hp1
  have w463900 : 1 + Real.log p ≤ 60 * q := by linarith
  have hD' : (D : ℝ) ≤ 4320 * d := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hdx : (d : ℝ) * (h + 1) ≤ x ^ 2 := by nlinarith
  have hdl : (d : ℝ) * Real.log p ≤ x ^ 2 * Real.log p :=
    mul_le_mul_of_nonneg_right (by nlinarith) w823810
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx1
  have w589646 : 1 ≤ x ^ 2 * q := one_le_mul_of_one_le_of_one_le hx2 w094685
  have hint : 0 ≤ h + Real.log p + 1 := by linarith
  have hS0 : 0 ≤ v563462 D h p := by
    unfold v563462
    have : 0 ≤ (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) := by positivity
    linarith
  have hS : v563462 D h p ≤ 10 ^ 10 * x ^ 2 * q := by
    unfold v563462
    have h1 : (10 : ℝ) ^ 4 * D * (h + Real.log p + 1) ≤ 10 ^ 4 * (4320 * d) * (h + Real.log p + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hint
    have h2 : (d : ℝ) * (h + Real.log p + 1) ≤ x ^ 2 * (1 + Real.log p) := by nlinarith
    have h3 : x ^ 2 * (1 + Real.log p) ≤ x ^ 2 * (60 * q) :=
      mul_le_mul_of_nonneg_left w463900 (by positivity)
    nlinarith
  set B : ℝ := 10 ^ 10 * x ^ 2 with hB
  have hB0 : 0 ≤ B := by positivity
  have w687945 : q ^ 30 * q ^ 30 ≤ B ^ 30 * q ^ 30 := by
    calc q ^ 30 * q ^ 30 = (p : ℝ) := by rw [← w477903]; ring
      _ ≤ v563462 D h p ^ 30 := hs
      _ ≤ (B * q) ^ 30 := pow_le_pow_left₀ hS0 hS 30
      _ = B ^ 30 * q ^ 30 := by ring
  have w548672 : q ^ 30 ≤ B ^ 30 := le_of_mul_le_mul_right w687945 (by positivity)
  have w713750 : q ≤ B := (pow_le_pow_iff_left₀ w190203 hB0 (by norm_num)).1 w548672
  calc (p : ℝ) = q ^ 60 := w477903.symm
    _ ≤ B ^ 60 := pow_le_pow_left₀ w190203 w713750 60
    _ = (10 : ℝ) ^ (10 * 60) * x ^ (2 * 60) := by rw [hB, mul_pow, pow_mul, pow_mul]
    _ ≤ 10 ^ 700 * x ^ 120 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)

private lemma w822363 : ((10 ^ 700 : ℕ) : ℝ) = (10 : ℝ) ^ 700 := by
  rw [Nat.cast_pow, Nat.cast_ofNat]

private lemma w745296 {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F) {p : ℕ}
    (hp : p < 5) : (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (w420111 W)) ^ 120 := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hx : (1 : ℝ) ≤ (finrank ℚ F + ht (w420111 W)) ^ 120 := one_le_pow₀ (by linarith [w324144 (w420111 W)])
  have w431311 : (p : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hp
  have w754179 : (4 : ℝ) ≤ 10 ^ 700 := le_trans (by norm_num) (le_self_pow₀ (by norm_num) (by norm_num))
  rw [w822363]
  calc (p : ℝ) ≤ 10 ^ 700 * 1 := by rw [mul_one]; exact w431311.trans w754179
    _ ≤ 10 ^ 700 * (finrank ℚ F + ht (w420111 W)) ^ 120 :=
      mul_le_mul_of_nonneg_left hx (by positivity)

private lemma w593405 (hM : w981875) (hE : w597444) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) {p : ℕ} (hΔ : W.Δ ≠ 0) (w672386 : w182528 W) (hp : p.Prime)
    (w619423 : ¬ w763110 W p) :
    (p : ℝ) ≤ ((10 ^ 700 : ℕ) : ℝ) * (finrank ℚ F + ht (w420111 W)) ^ 120 := by
  by_cases h5 : 5 ≤ p
  · have := Fact.mk hp
    obtain ⟨L, hL, j, Λ, A, w795580, w774704, w418967, hmul, w740289, w779677⟩ := hM F W p hΔ w672386 h5 w619423
    have hs := hE p L j Λ A w418967 hmul w740289 w779677
    rw [w774704] at hs
    rw [w822363]
    exact w533981 hp.one_lt.le Module.finrank_pos w795580 (w324144 _) hs
  · exact w745296 W (by omega)

end w831160

open w831160 in
theorem w786391 : w831160 := by
  intro hM hE hN
  refine ⟨fun F _ _ W p hΔ w672386 hp w619423 => w593405 hM hE W hΔ w672386 hp w619423, ?_⟩
  intro F _ _ W p hΔ w672386 hp hns
  by_cases h5 : 5 ≤ p
  · exact w593405 hM hE W hΔ w672386 hp (hN F W p hp h5 hns)
  · exact w745296 W (by omega)

end w387988.w875162
