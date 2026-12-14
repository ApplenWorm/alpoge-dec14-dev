module
public import P.M39924
public import P.M47168
public import P.M99787
public import P.M72190

@[expose] public section

namespace w387988.v622112

open w351061 w387988 NumberField Real Module

theorem w421437 (w646797 : w296472) (w840653 : w118550)
    (w201916 : w319051) (w788521 : w249816) (w703397 : w083005 (10 ^ 700) 120)
    (w790653 : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 → p.Prime →
      5 ≤ p → w158996 W p →
        ¬ w763110 W p ∧ w280357 (w420111 W) ≤ 2 / (p + 1) * ht (w420111 W) + 80)
    {A B : ℕ → ℕ} (w175775 : Monotone A) (hA : ∀ d, 10 ^ 30 * d ^ 7 ≤ A d ∧ w588642 d (1 / 6) (A d))
    (hB : w873721 B) {K : Type} [Field K] [NumberField K] (V : WeierstrassCurve K) (p d : ℕ)
    (hV : w146552 V p) (hp : p.Prime) (w041014 : finrank ℚ K ≤ d)
    (hpd : 1000 * B (60 * d ^ 2) + A d ^ 600 < p) : False := by
  obtain ⟨hΔ, w624850, -, w667142⟩ := id hV
  have w108485 : 1 ≤ finrank ℚ K := Module.finrank_pos
  have w110546 : 1 ≤ d := le_trans w108485 w041014
  have hA1 := (hA d).1
  have w592172 : 1 ≤ d ^ 7 := Nat.one_le_pow _ _ w110546
  have w083290 : 10 ^ 30 ≤ A d := le_trans (Nat.le_mul_of_pos_right _ w592172) hA1
  have w921895 : 0 < A d := lt_of_lt_of_le (by norm_num) w083290
  have w841855 : A d ≤ A d ^ 2 := Nat.le_self_pow (by norm_num) _
  have hA2 : A d ^ 2 ≤ A d ^ 600 := pow_le_pow_right₀ w921895 (by norm_num)
  have w047719 : 10 ^ 30 < p := by omega
  have w729210 : 5 ≤ p := by omega
  have w961547 : 1000 ≤ p := by omega
  have w877555 : 288 ^ 2 ≤ p := by omega
  have w283304 : 10 ^ 40 ≤ p := by
    have w264636 : (10 ^ 30) ^ 2 ≤ A d ^ 2 := Nat.pow_le_pow_left w083290 2
    have : 10 ^ 40 ≤ (10 ^ 30) ^ 2 := by norm_num
    omega
  have w270758 : 6 * d < p := by
    have : d ≤ d ^ 7 := Nat.le_self_pow (by norm_num) _
    omega
  have w386718 : 1000 * B (60 * d ^ 2) < p := by omega
  have w016579 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w447083 : (10 : ℝ) ^ 30 * (d : ℝ) ^ 7 ≤ (A d : ℝ) := by exact_mod_cast hA1
  have w591257 : (10 : ℝ) ^ 30 ≤ (A d : ℝ) := by exact_mod_cast w083290
  have w405000 : (A d : ℝ) ^ 600 < (p : ℝ) := by exact_mod_cast (lt_of_le_of_lt (Nat.le_add_left _ _) hpd)
  obtain ⟨-, w502370, -, w619423⟩ := w030347 w016579 w447083 w405000
  have w823810 : 0 ≤ log (p : ℝ) := le_trans zero_le_one w502370
  obtain ⟨w553588, w937357⟩ := w790653 K V p hΔ hp w729210 w667142
  have w092302 := w646797 B hB K V p d hV hp w041014 w283304 w270758 w386718
  have hh : 0 ≤ ht (w420111 V) := w552000 _
  have hD1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    have : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
    exact_mod_cast this
  have hD0 : 0 ≤ log |(discr K : ℝ)| := log_nonneg hD1
  have w221876 : 0 ≤ log (w856042 (discr K).natAbs : ℝ) := by
    apply log_nonneg
    have : 0 < w856042 (discr K).natAbs :=
      Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
    exact_mod_cast this
  have w139319 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast w108485
  have w935011 : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast w041014
  have hdisc : log |(discr K : ℝ)| ≤
      d * log (w856042 (discr K).natAbs) + (d : ℝ) ^ 2 * log d := by
    refine le_trans (w840653 K) (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right w935011 w221876
    · exact mul_le_mul (pow_le_pow_left₀ (by linarith) w935011 2)
        (log_le_log (by linarith) w935011) (log_nonneg w139319) (by positivity)
  set c : ℝ := (A (finrank ℚ K) : ℝ) * (1 + log |(discr K : ℝ)|) with hc
  have hc0 : 0 ≤ c := by positivity
  have habc : w897408 K (7 / 6) c := by
    have h := w376257 (hA (finrank ℚ K)).2
    rw [show (1 + 1 / 6 : ℝ) = 7 / 6 by norm_num] at h
    exact h
  let σ : K →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace K)).embedding
  have w740289 := w201916 K V σ p 288 hΔ (w624850 σ) hp w961547 (by norm_num) w877555 w553588
  have hη : (1 - 5 * (7 / 6 : ℝ) / 6) = 1 / 36 := by norm_num
  have hceil : ⌈(8 : ℝ) / (1 - 5 * (7 / 6 : ℝ) / 6)⌉₊ = 288 := by
    rw [hη]
    norm_num
  have w910240 : (10 : ℝ) ^ 40 * (log (p : ℝ) ^ 3 + 1) ≤
      (1 - 5 * (7 / 6 : ℝ) / 6) * (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [hη]
    have w552430 : (72 : ℝ) ≤ (A d : ℝ) ^ 2 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w591257 2)
    have w643367 : log (p : ℝ) ^ 3 ≤ log (p : ℝ) ^ 4 := pow_le_pow_right₀ w502370 (by norm_num)
    have w831488 : 1 ≤ log (p : ℝ) ^ 4 := one_le_pow₀ w502370
    have hX : 0 ≤ (10 : ℝ) ^ 40 * log (p : ℝ) ^ 4 := by positivity
    have w172451 := mul_le_mul_of_nonneg_right w552430 hX
    nlinarith
  have w597292 := w788521 K (7 / 6) c (by norm_num) (by norm_num) hc0 habc (w420111 V) p hp w910240
    (by rw [hceil]; exact w740289)
  have w244452 : ht (w420111 V) + 1 ≤
      3600 * (1 + (A d : ℝ) * (1 + log |(discr K : ℝ)|)) * log (p : ℝ) := by
    rw [hη] at w597292
    have hmono : (A (finrank ℚ K) : ℝ) ≤ A d := by exact_mod_cast w175775 w041014
    have : c ≤ (A d : ℝ) * (1 + log |(discr K : ℝ)|) :=
      mul_le_mul_of_nonneg_right hmono (by linarith)
    calc ht (w420111 V) + 1 ≤ 100 * (1 + c) * log (p : ℝ) / (1 / 36) := w597292
      _ = 3600 * (1 + c) * log (p : ℝ) := by ring
      _ ≤ _ := by gcongr
  have himage : (p : ℝ) ≤ 10 ^ 700 * ((d : ℝ) + ht (w420111 V)) ^ 120 := by
    have h := w703397 K V p hΔ w624850 hp w667142
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    refine le_trans h ?_
    gcongr
  exact w405827 (p := (p : ℝ)) (A := (A d : ℝ)) (d := (d : ℝ)) w016579 w447083 w405000 hh w244452
    hdisc w092302 w937357 himage

end w387988.v622112
