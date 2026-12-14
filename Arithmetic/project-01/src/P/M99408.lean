import Mathlib
import P.M81185
import P.M34819
import P.M16059
import P.M29524
import P.M12491

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.w558279

noncomputable section

theorem w089393 {V : ℝ} (hV : 2 ≤ V) (j : ℕ) : (2 : ℝ) ^ j ≤ V ^ j :=
  pow_le_pow_left₀ (by norm_num) hV j

theorem w883499 {V : ℝ} (hV : 2 ≤ V) : 1 ≤ V := by linarith

theorem w773047 {V A c : ℝ} (hV : 2 ≤ V) (w030833 : A ≤ V) (hc0 : 0 ≤ c) (j B : ℕ)
    (hc : c ≤ 2 ^ j) : 1024 * A * c ^ (B + 4) + 1 ≤ V ^ (12 + j * (B + 4)) := by
  have hV1 := w883499 hV
  have hP : c ^ (B + 4) ≤ V ^ (j * (B + 4)) := by
    calc c ^ (B + 4) ≤ ((2 : ℝ) ^ j) ^ (B + 4) := pow_le_pow_left₀ hc0 hc _
      _ ≤ (V ^ j) ^ (B + 4) := pow_le_pow_left₀ (by positivity) (w089393 hV j) _
      _ = V ^ (j * (B + 4)) := by rw [← pow_mul]
  set P := V ^ (j * (B + 4)) with w513159
  have hP1 : 1 ≤ P := one_le_pow₀ hV1
  have hcp : 0 ≤ c ^ (B + 4) := pow_nonneg hc0 _
  have w206190 : (2048 : ℝ) ≤ V ^ 11 := by
    have := w089393 hV 11
    norm_num at this
    linarith
  have e : V ^ (12 + j * (B + 4)) = V ^ 11 * V * P := by
    rw [w513159, pow_add, show (12 : ℕ) = 11 + 1 from rfl, pow_succ]
  rw [e]
  have s1 : 1024 * A * c ^ (B + 4) ≤ 1024 * V * P := by
    have := mul_le_mul w030833 hP hcp (by linarith)
    nlinarith
  have s2 : (1 : ℝ) ≤ V * P := by nlinarith
  have w624511 : 1024 * V * P + 1 ≤ 2048 * (V * P) := by nlinarith
  have w886459 : 2048 * (V * P) ≤ V ^ 11 * (V * P) := mul_le_mul_of_nonneg_right w206190 (by positivity)
  nlinarith

theorem w605698 {V A : ℝ} (hV : 2 ≤ V) (w030833 : A ≤ V) (B : ℕ) :
    w099071.G.w978787.w219224 A B 6 ≤ V ^ (12 + 6 * (B + 4)) := by
  unfold w099071.G.w978787.w219224
  exact w773047 hV w030833 (by norm_num) 6 B (by norm_num)

theorem w156477 {V A : ℝ} (hV : 2 ≤ V) (w030833 : A ≤ V) (B : ℕ) :
    w099071.G.w978787.w219224 A B 72 ≤ V ^ (12 + 9 * (B + 4)) := by
  unfold w099071.G.w978787.w219224
  exact w773047 hV w030833 (by norm_num) 9 B (by norm_num)

theorem w524303 {A : ℝ} (hA1 : 1 ≤ A) (B m : ℕ) : 1 ≤ w099071.G.w978787.w219224 A B m := by
  unfold w099071.G.w978787.w219224
  have : 0 ≤ 1024 * A * (6 * (m : ℝ)) ^ (B + 4) := by positivity
  linarith

theorem w012631 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (w030833 : A ≤ V) (B : ℕ) :
    w099071.G.w978787.v452230 A B ≤
      V ^ (3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2))) := by
  have hV1 := w883499 hV
  unfold w099071.G.w978787.v452230
  have hk := w605698 hV w030833 B
  have w532320 : 0 ≤ w099071.G.w978787.w219224 A B 6 := by linarith [w524303 hA1 B 6]
  have w911673 : (6 : ℝ) ≤ V ^ 3 := by
    have := w089393 hV 3
    norm_num at this
    linarith
  have hc : w733392.w063649 ^ 2 ≤ V ^ 14400 := by
    unfold w733392.w063649
    have w754179 : (10 : ℝ) ≤ V ^ 4 := by
      have := w089393 hV 4
      norm_num at this
      linarith
    calc ((10 : ℝ) ^ 1800) ^ 2 = (10 : ℝ) ^ 3600 := by rw [← pow_mul]
      _ ≤ (V ^ 4) ^ 3600 := pow_le_pow_left₀ (by norm_num) w754179 _
      _ = V ^ 14400 := by rw [← pow_mul]
  have w493178 : (360 : ℝ) ≤ V ^ 9 := by
    have := w089393 hV 9
    norm_num at this
    linarith
  have hkp : w099071.G.w978787.w219224 A B 6 ^ (w733392.w456038 + 2) ≤
      V ^ ((12 + 6 * (B + 4)) * (w733392.w456038 + 2)) := by
    calc w099071.G.w978787.w219224 A B 6 ^ (w733392.w456038 + 2) ≤ (V ^ (12 + 6 * (B + 4))) ^ (w733392.w456038 + 2) :=
          pow_le_pow_left₀ w532320 hk _
      _ = _ := by rw [← pow_mul]
  have w660186 : 360 * w099071.G.w978787.w219224 A B 6 ^ (w733392.w456038 + 2) ≤
      V ^ (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2)) := by
    rw [pow_add V 9 ((12 + 6 * (B + 4)) * (w733392.w456038 + 2))]
    exact mul_le_mul w493178 hkp (pow_nonneg w532320 _) (pow_nonneg (by linarith) _)
  have w012825 : (360 * w099071.G.w978787.w219224 A B 6 ^ (w733392.w456038 + 2)) ^ 360 ≤
      V ^ (360 * (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2))) := by
    calc (360 * w099071.G.w978787.w219224 A B 6 ^ (w733392.w456038 + 2)) ^ 360 ≤
          (V ^ (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2))) ^ 360 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg w532320 _)) w660186 _
      _ = _ := by rw [← pow_mul, mul_comm]
  rw [pow_add V (3 + 14400) (360 * (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2))), pow_add V 3 14400]
  have w185385 : 0 ≤ w733392.w063649 ^ 2 := sq_nonneg _
  have t1 : 6 * w733392.w063649 ^ 2 ≤ V ^ 3 * V ^ 14400 :=
    mul_le_mul w911673 hc w185385 (pow_nonneg (by linarith) _)
  exact mul_le_mul t1 w012825 (pow_nonneg (mul_nonneg (by norm_num) (pow_nonneg w532320 _)) _)
    (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _))

theorem w181904 {V A : ℝ} (hV : 2 ≤ V) (hA1 : 1 ≤ A) (w030833 : A ≤ V) (B : ℕ) :
    w099071.G.w978787.v799816 A B 15 ≤ V ^ (4 * (10 + (12 + 9 * (B + 4)) * w733392.w456038)) := by
  have hV1 := w883499 hV
  unfold w099071.G.w978787.v799816
  have hk := w156477 hV w030833 B
  have w578897 := w524303 hA1 B 72
  have hkp : w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 ≤ V ^ ((12 + 9 * (B + 4)) * w733392.w456038) := by
    calc w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 ≤ (V ^ (12 + 9 * (B + 4))) ^ w733392.w456038 :=
          pow_le_pow_left₀ (by linarith) hk _
      _ = _ := by rw [← pow_mul]
  have w644138 : 1 ≤ w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 := one_le_pow₀ w578897
  have w754179 : (1024 : ℝ) ≤ V ^ 10 := by
    have := w089393 hV 10
    norm_num at this
    linarith
  have w660186 : 576 * w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 + 15 ≤
      V ^ (10 + (12 + 9 * (B + 4)) * w733392.w456038) := by
    rw [pow_add V 10 ((12 + 9 * (B + 4)) * w733392.w456038)]
    have : 576 * w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 + 15 ≤
        1024 * w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 := by linarith
    refine this.trans ?_
    exact mul_le_mul w754179 hkp (by linarith) (pow_nonneg (by linarith) _)
  calc (576 * w099071.G.w978787.w219224 A B 72 ^ w733392.w456038 + 15) ^ 4 ≤
        (V ^ (10 + (12 + 9 * (B + 4)) * w733392.w456038)) ^ 4 :=
        pow_le_pow_left₀ (by linarith) w660186 _
    _ = _ := by rw [← pow_mul, mul_comm]

theorem w605154 (B : ℕ) :
    3 + 14400 + 360 * (9 + (12 + 6 * (B + 4)) * (w733392.w456038 + 2)) +
      2 * w099071.G.w978787.w927159 B ≤ w160848.w927159 B := by
  unfold w099071.G.w978787.w927159 w160848.w927159 w733392.w456038
  norm_num
  nlinarith

theorem w556469 (B : ℕ) :
    4 * (10 + (12 + 9 * (B + 4)) * w733392.w456038) + w099071.G.w978787.w927159 B ≤ w160848.w927159 B := by
  unfold w099071.G.w978787.w927159 w160848.w927159 w733392.w456038
  norm_num
  nlinarith

theorem w200044 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m * m) :
    w099071.G.w778853 A B d ≤ (2 * A * m) ^ w160848.w927159 B := by
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; omega
    · exact h
  have w670618 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  set V : ℝ := 2 * A * m with w165578
  have hV : 2 ≤ V := by nlinarith
  have hV1 := w883499 hV
  have w030833 : A ≤ V := by nlinarith
  have w455733 : (m : ℝ) ≤ V := by nlinarith
  have h1 := w099071.G.w978787.w245124 A (by linarith) B d hd
  have h2 := w012631 hV hA1 w030833 B
  have hdr : (d : ℝ) ≤ V ^ 2 := by
    have : (d : ℝ) ≤ (m : ℝ) * m := by exact_mod_cast hdm
    nlinarith
  have h3 : (d : ℝ) ^ w099071.G.w978787.w927159 B ≤ V ^ (2 * w099071.G.w978787.w927159 B) := by
    calc (d : ℝ) ^ w099071.G.w978787.w927159 B ≤ (V ^ 2) ^ w099071.G.w978787.w927159 B :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
      _ = _ := by rw [← pow_mul]
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (w605154 B)

theorem w635055 {A : ℝ} (hA1 : 1 ≤ A) (B d m : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    w099071.G.w468464 A B d 15 ≤ (2 * A * m) ^ w160848.w927159 B := by
  have w670618 : (1 : ℝ) ≤ m := by exact_mod_cast hd.trans hdm
  set V : ℝ := 2 * A * m with w165578
  have hV : 2 ≤ V := by nlinarith
  have hV1 := w883499 hV
  have w030833 : A ≤ V := by nlinarith
  have w455733 : (m : ℝ) ≤ V := by nlinarith
  have h1 := w099071.G.w978787.w301576 A (by linarith) B d hd 15 (by norm_num)
  have h2 := w181904 hV hA1 w030833 B
  have hdr : (d : ℝ) ≤ V := le_trans (by exact_mod_cast hdm) w455733
  have h3 : (d : ℝ) ^ w099071.G.w978787.w927159 B ≤ V ^ w099071.G.w978787.w927159 B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hdr _
  refine h1.trans ?_
  refine (mul_le_mul h2 h3 (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hV1 (w556469 B)

end

end w160848.w558279

namespace w160848.w558279

open w099071

noncomputable section

theorem w457535 (hW : w160848.w492572) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : w733392.w386165 A B)
    (w042989 : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ w042989) (w416359 : ℂ) (b c : ℤ) (w551961 : w416359 ∈ v017302)
    (hq : w416359 ^ 2 + (b : ℂ) * w416359 + (c : ℂ) = 0) (hj0 : w478872 w416359 ∈ w042989)
    (hsq : ∃ r ∈ w042989, r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤
      (8 * (6 * (Module.finrank ℚ w042989 : ℝ)) *
        (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 + 15) ^ 4 := by
  obtain ⟨r, w536650, w367731⟩ := hsq
  have w579870 : 1 ≤ Module.finrank ℚ w042989 := Module.finrank_pos
  have w833145 : (1 : ℝ) ≤ (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ w733392.w176945 A B (6 * Module.finrank ℚ w042989) by
      have := w733392.w936218 hA B (show 1 ≤ 6 * Module.finrank ℚ w042989 by omega); omega))
  set K' : ℝ := (w733392.w176945 A B (6 * Module.finrank ℚ w042989) : ℝ) ^ w733392.w456038 with hK'
  set d0 : ℝ := (Module.finrank ℚ w042989 : ℝ) with w685997
  have w364810 : (1 : ℝ) ≤ d0 := by rw [w685997]; exact_mod_cast w579870
  set Z : ℝ := 8 * (6 * d0) * K' + 15 with w512847
  have hZC : (15 : ℝ) ≤ Z := by nlinarith
  have hy : 0 < w416359.im := w551961
  have w178158 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * w416359.im ^ 2 := by
    have w795422 := congrArg Complex.re hq
    have w588651 := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at w795422 w588651
    have hb : (b : ℝ) = -2 * w416359.re := by
      have e : ((b : ℝ) + 2 * w416359.re) * w416359.im = 0 := by linear_combination w588651
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * w416359.im ^ 2 := by
      push_cast
      rw [hb] at w795422 ⊢
      linear_combination (-4) * w795422
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : (2 : ℝ) ≤ w416359.im
  · have w463900 := hW.1 w416359 hY
    obtain ⟨d1, N, w110546, hN1, hNX, w613879, w869464⟩ :=
      w099071.G.w688363.w322953 A B hA hU w042989 hF0 w416359 b c w551961 hq hj0 r w536650 w367731
    have w646106 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have w624816 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans w624816 w646106
    have w854993 : (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast w099071.G.w688363.w714134 (by linarith) B w110546) _
    have hK0 : (0 : ℝ) ≤ (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := pow_nonneg (Nat.cast_nonneg _) _
    rcases w869464 with hc1 | w009678
    · have h1 : (N : ℝ) ≤ (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := by exact_mod_cast hc1
      have w903614 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast              w613879
      have w081952 : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ w081952 (by norm_num)
    · have w587115 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := w099071.G.w319880 X hX1
      have w473109 : 0 ≤ (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 := mul_nonneg (Nat.cast_nonneg _) hK0
      have w223204 : (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [w685997]; exact_mod_cast w110546) w854993 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 * Real.log (6 * N)) ≤
          (d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038 * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans w587115 hq4) w473109
      have w406896 : 2 * Real.pi * w416359.im - 10 ≤
          8 * ((d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans w463900 w009678) h2
        linarith
      have w144009 : 8 * ((d1 : ℝ) * (w733392.w176945 A B d1 : ℝ) ^ w733392.w456038) + 15 ≤ Z := by
        rw [w512847]
        linarith
      exact w099071.G.w688363.w330684 X w416359.im 10 _ Z 15 hy w178158 hX1 w473109 w144009 (by norm_num)
        (by norm_num) w406896
  · push Not at hY
    have h1 : X ≤ (15 : ℝ) ^ 4 := by
      rw [w178158]
      nlinarith
    calc X ≤ (15 : ℝ) ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by norm_num) hZC 4

theorem w144727 (hW : w160848.w492572) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : w733392.w386165 A B)
    (F : IntermediateField ℚ ℂ) (hF : FiniteDimensional ℚ F) (x : ℂ) (hx : x ∈ F) (w672386 : w974330 x) :
    w160848.w843272 (w099071.G.w468464 A B (Module.finrank ℚ F) 15) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ w099071.G.w468464 A B (Module.finrank ℚ F) 15 ∧ w528275 N x x := by
  obtain ⟨τ, a0, w277002, c0, ha0, w190203, rfl⟩ := w672386
  obtain ⟨a, b, c, ha, hp, hq⟩ := w099071.G.w688363.w090716 (τ : ℂ) a0 w277002 c0 ha0 w190203
  have hτ : (τ : ℂ) ∈ v017302 := τ.im_pos
  have w123259 : w478872 (τ : ℂ) ∈ F := by rw [w018188]; exact hx
  obtain ⟨F', w528654, w160714, w795580, hj, r, w461320, w367731⟩ :=
    w099071.G.w772425 F hF τ a b c hτ ha hp hq w123259
  have w288061 : (a : ℂ) * τ ∈ v017302 := by
    show 0 < ((a : ℂ) * τ).im
    have : ((a : ℂ) * (τ : ℂ)).im = (a : ℝ) * (τ : ℂ).im := by simp
    rw [this]
    exact mul_pos (by exact_mod_cast ha) τ.im_pos
  have hq' : ((a : ℂ) * τ) ^ 2 + (b : ℂ) * ((a : ℂ) * τ) + ((a * c : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination (a : ℂ) * hq
  have hD : b ^ 2 - 4 * (a * c) = b ^ 2 - 4 * a * c := by ring
  have hsq : ∃ r ∈ F', r ^ 2 = ((b ^ 2 - 4 * (a * c) : ℤ) : ℂ) := ⟨r, w461320, by rw [w367731, hD]⟩
  have w700477 := w457535 hW A B hA hU F' w160714 ((a : ℂ) * τ) b (a * c) w288061 hq' hj hsq
  rw [hD] at w700477
  have hbd' : ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) ≤ w099071.G.w468464 A B (Module.finrank ℚ F) 15 :=
    le_trans w700477 (w099071.G.w688363.w214810 (by linarith) B w795580 (by norm_num))
  refine ⟨⟨τ, a, b, c, ha.ne', hq, rfl, hbd'⟩, ?_⟩
  set κ : ℤ := (3 - b) / 2 with hκ
  have hκ' : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  obtain ⟨hM, hP, hlo, hhi⟩ := w099071.J.w492081.2.2.2.1 τ a b c κ hτ ha.ne' hq hp hκ'
  have hrel := w099071.J.w492081.2.1.1 (w099071.J.w827608 a b c κ) τ τ hτ hM
  rw [w099071.J.w451247.w982816 hP] at hrel
  simp only [Nat.cast_one, one_pow, Int.ediv_one] at hrel
  rw [w018188] at hrel
  set g := (w099071.J.w827608 a b c κ).det with hg
  have h2 : (2 : ℝ) ≤ (g : ℝ) := le_trans (le_max_left _ _) hlo
  have h2' : 2 ≤ g := by exact_mod_cast h2
  refine ⟨g.toNat, by omega, ?_, hrel⟩
  have w469849 : ((g.toNat : ℕ) : ℝ) = (g : ℝ) := by
    have : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg (by omega)
    exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) this
  rw [w469849]
  have w168975 : (g : ℝ) ≤ ((|b ^ 2 - 4 * a * c| : ℤ) : ℝ) := by exact_mod_cast hhi
  exact le_trans w168975 hbd'

end

end w160848.w558279

namespace w160848.w558279

noncomputable section

theorem w193635 {X Y : ℝ} {x : ℂ} (h : w160848.w843272 X x) (hXY : X ≤ Y) : w160848.w843272 Y x := by
  obtain ⟨τ, a, b, c, ha, hq, hx, hb⟩ := h
  exact ⟨τ, a, b, c, ha, hq, hx, hb.trans hXY⟩

open Polynomial IntermediateField w099071 w099071.C in
theorem w551842 (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : w733392.w386165 A B) (r : ℕ) (t : Fin r → ℂ)
    (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x y : ℂ) (N : ℕ) (hxa : IsAlgebraic (w297251 t) x)
    (hya : IsAlgebraic (w297251 t) y) (hdx : (minpoly (w297251 t) x).natDegree ≤ m)
    (hdy : (minpoly (w297251 t) y).natDegree ≤ m) (w641499 : ¬ w974330 x) (w245098 : w528275 N x y) :
    (N : ℝ) ≤ (2 * A * m) ^ w160848.w927159 B := by
  classical
  have w536209 : w139207 := w306120 w099071.G.w317324
  have w234689 : w534748 := w345289
  have w726338 : w790561 := w063494
  have w736210 : w400965 := w643184
  have w320672 : w099071.G.w847895 := w099071.G.w526063
  have w388537 : w099071.J.w935334 := w099071.J.w128835
  have hfin := w536209 A B hA hU m
  let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
  have hbx : aeval x b ≠ 0 := by
    simp only [b, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro c' hc' h0
    rw [Set.Finite.mem_toFinset] at hc'
    exact w641499 (w238573.w165945 w736210 w320672 w388537 c' x hc'.1 (w238573.w555196 c' hc'.2.1) h0)
  have hN : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0
      exact absurd w245098 (w684496 _ _)
    · exact h0
  obtain ⟨q, Ψ, hΨ⟩ := w234689 N hN
  have hxy := (hΨ x y).1 w245098
  obtain ⟨a, x', y', w393885, w252118, w208548, hP⟩ := w726338 r t ht m x y hxa hya hdx hdy b hbx
  have w768060 : w528275 N (x' : ℂ) (y' : ℂ) := by
    refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
    have h1 := hP (w238573.w280127 (Ψ j)) (by
      rw [w238573.w470427]
      simpa using hxy j)
    rw [w238573.w470427] at h1
    simpa using h1
  have w407409 : ¬ w974330 (x' : ℂ) := by
    intro w672386
    apply w393885
    simp only [b, map_prod]
    refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
    rw [Set.Finite.mem_toFinset]
    exact ⟨w672386, x'.2, w252118⟩
  have hix := w238573.w555196 (x' : ℂ) x'.2
  have w265220 := w238573.w555196 (y' : ℂ) y'.2
  have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
  have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional w265220
  have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
  have hbound := w099071.G.w847240 A B hA hU (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) w407409 w768060
  have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
    refine (finrank_sup_le _ _).trans ?_
    rw [adjoin.finrank hix, adjoin.finrank w265220]
    exact Nat.mul_le_mul w252118 w208548
  have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
  exact hbound.trans (w200044 hA B _ m hpos hfr)

open Polynomial IntermediateField w099071 w099071.C in
theorem v888293 (hW : w160848.w492572) (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : w733392.w386165 A B) (r : ℕ)
    (t : Fin r → ℂ) (ht : AlgebraicIndependent ℚ t) (m : ℕ) (x : ℂ)
    (hdx : (minpoly (w297251 t) x).natDegree ≤ m) (w672386 : w974330 x) :
    w160848.w843272 ((2 * A * m) ^ w160848.w927159 B) x ∧
      ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ (2 * A * m) ^ w160848.w927159 B ∧ w528275 N x x := by
  obtain ⟨w314287, w595136, hm0⟩ := (w099071.J.w128835 x).1 w672386
  have w975747 : x ∈ algebraicClosure ℚ ℂ := w340488 w314287 w595136 x hm0
  have w877104 := w557536 w063494 r t ht m x w975747 hdx
  have hix := w238573.w555196 x w975747
  have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
  obtain ⟨hC, N, hN2, w285842, hmN⟩ := w144727 hW A B hA hU ℚ⟮x⟯ hfd x (mem_adjoin_simple_self ℚ x) w672386
  have w110546 : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
  have hX := w635055 hA B (Module.finrank ℚ ℚ⟮x⟯) m (by rw [adjoin.finrank hix]; exact w110546)
    (by rw [adjoin.finrank hix]; exact w877104)
  exact ⟨w193635 hC hX, N, hN2, w285842.trans hX, hmN⟩

end

end w160848.w558279

namespace w160848

theorem w036808 (hW : w492572) : w558279 := by
  intro A B hA hU r t ht m
  refine ⟨fun x y N hxa hya hdx hdy w641499 w245098 =>
    w160848.w558279.w551842 A B hA hU r t ht m x y N hxa hya hdx hdy w641499 w245098, ?_⟩
  intro x _ hdx w672386
  exact w160848.w558279.v888293 hW A B hA hU r t ht m x hdx w672386

end w160848
