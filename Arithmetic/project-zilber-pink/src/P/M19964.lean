import Mathlib
import P.M18978

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.G.w978787

noncomputable section

def w219224 (A : ℝ) (B m : ℕ) : ℝ := 1024 * A * (6 * (m : ℝ)) ^ (B + 4) + 1

theorem w967602 (A : ℝ) (hA : 0 ≤ A) (B m : ℕ) : 0 ≤ w219224 A B m := by
  unfold w219224
  positivity

theorem w420636 (A : ℝ) (hA : 0 ≤ A) (B m d : ℕ) (hd : 1 ≤ d) :
    (w733392.w176945 A B (m * d) : ℝ) ≤ w219224 A B m * (d : ℝ) ^ (B + 4) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have w238492 : (1 : ℝ) ≤ (d : ℝ) ^ (B + 4) := one_le_pow₀ hD
  have h0 : 0 ≤ 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) := by positivity
  have h1 := (Nat.ceil_lt_add_one h0).le
  have h2 : 1024 * A * (6 * ((m * d : ℕ) : ℝ)) ^ (B + 4) =
      1024 * A * (6 * (m : ℝ)) ^ (B + 4) * (d : ℝ) ^ (B + 4) := by
    push_cast
    ring
  unfold w733392.w176945 w219224
  rw [h2] at h1 ⊢
  rw [add_mul, one_mul]
  linarith

def w927159 (B : ℕ) : ℕ := (B + 4) * (w733392.w456038 + 2) * 360

def v452230 (A : ℝ) (B : ℕ) : ℝ := 6 * w733392.w063649 ^ 2 * (360 * w219224 A B 6 ^ (w733392.w456038 + 2)) ^ 360

def v799816 (A : ℝ) (B : ℕ) (C : ℝ) : ℝ := (576 * w219224 A B 72 ^ w733392.w456038 + C) ^ 4

theorem w252427 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (k : ℕ) (c : ℝ) :
    6 * c ^ 2 * (360 * (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      6 * c ^ 2 * (360 * w219224 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hk := w420636 A hA B 6 d hd
  have hK0 : (0 : ℝ) ≤ (w733392.w176945 A B (6 * d) : ℝ) := Nat.cast_nonneg _
  have w058584 := w967602 A hA B 6
  have s1 : (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2) ≤
      w219224 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)) := by
    calc (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2) ≤ (w219224 A B 6 * (d : ℝ) ^ (B + 4)) ^ (k + 2) :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have s2 : (360 * (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
      (360 * w219224 A B 6 ^ (k + 2)) ^ 360 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
    calc (360 * (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
          (360 * (w219224 A B 6 ^ (k + 2) * (d : ℝ) ^ ((B + 4) * (k + 2)))) ^ 360 := by
          apply pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hK0 _))
          linarith
      _ = _ := by rw [← mul_assoc, mul_pow, ← pow_mul]
  have w911673 : (0 : ℝ) ≤ 6 * c ^ 2 := by positivity
  calc 6 * c ^ 2 * (360 * (w733392.w176945 A B (6 * d) : ℝ) ^ (k + 2)) ^ 360 ≤
        6 * c ^ 2 * ((360 * w219224 A B 6 ^ (k + 2)) ^ 360 *
          (d : ℝ) ^ ((B + 4) * (k + 2) * 360)) := mul_le_mul_of_nonneg_left s2 w911673
    _ = _ := (mul_assoc _ _ _).symm

theorem w245124 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) :
    w778853 A B d ≤ v452230 A B * (d : ℝ) ^ w927159 B := by
  unfold w778853 v452230 w927159
  have e : (2 * w733392.w602400) = ((360 : ℕ) : ℝ) := by norm_num [w733392.w602400]
  rw [e, Real.rpow_natCast]
  have e2 : ((360 : ℕ) : ℝ) = 360 := by norm_num
  rw [e2]
  exact w252427 A hA B d hd w733392.w456038 w733392.w063649

theorem w439771 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) (k : ℕ) :
    (8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
      (576 * w219224 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ ((B + 4) * (k + 2) * 360) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hk := w420636 A hA B 72 d hd
  have hK0 : (0 : ℝ) ≤ (w733392.w176945 A B (72 * d) : ℝ) := Nat.cast_nonneg _
  have w058584 := w967602 A hA B 72
  set P : ℕ := 1 + (B + 4) * k with hP
  have w758293 : (1 : ℝ) ≤ (d : ℝ) ^ P := one_le_pow₀ hD
  have s1 : (w733392.w176945 A B (72 * d) : ℝ) ^ k ≤
      w219224 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k) := by
    calc (w733392.w176945 A B (72 * d) : ℝ) ^ k ≤ (w219224 A B 72 * (d : ℝ) ^ (B + 4)) ^ k :=
          pow_le_pow_left₀ hK0 hk _
      _ = _ := by rw [mul_pow, ← pow_mul]
  have hPe : (d : ℝ) ^ P = (d : ℝ) * (d : ℝ) ^ ((B + 4) * k) := by
    rw [hP, pow_add, pow_one]
  have hkp : 0 ≤ w219224 A B 72 ^ k := pow_nonneg w058584 _
  have w579870 : (0 : ℝ) ≤ d := by linarith
  have s2 : 8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ k + C ≤
      (576 * w219224 A B 72 ^ k + C) * (d : ℝ) ^ P := by
    have t1 : 8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ k ≤
        576 * (d : ℝ) * (w219224 A B 72 ^ k * (d : ℝ) ^ ((B + 4) * k)) := by
      have := mul_le_mul_of_nonneg_left s1 (by positivity : (0 : ℝ) ≤ 576 * (d : ℝ))
      linarith
    have t2 : C ≤ C * (d : ℝ) ^ P := le_mul_of_one_le_right hC w758293
    rw [add_mul, hPe]
    rw [hPe] at t2
    nlinarith
  have s0 : 0 ≤ 8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ k + C := by positivity
  have hle : P * 4 ≤ (B + 4) * (k + 2) * 360 := by
    rw [hP]
    nlinarith [Nat.zero_le ((B + 4) * k)]
  calc (8 * (72 * (d : ℝ)) * (w733392.w176945 A B (72 * d) : ℝ) ^ k + C) ^ 4 ≤
        ((576 * w219224 A B 72 ^ k + C) * (d : ℝ) ^ P) ^ 4 := pow_le_pow_left₀ s0 s2 _
    _ = (576 * w219224 A B 72 ^ k + C) ^ 4 * (d : ℝ) ^ (P * 4) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD hle)
      positivity

theorem w301576 (A : ℝ) (hA : 0 ≤ A) (B d : ℕ) (hd : 1 ≤ d) (C : ℝ) (hC : 0 ≤ C) :
    w468464 A B d C ≤ v799816 A B C * (d : ℝ) ^ w927159 B := by
  unfold w468464 v799816 w927159
  exact w439771 A hA B d hd C hC w733392.w456038

theorem w762325 (A : ℝ) (hA : 0 ≤ A) (B : ℕ) : 0 ≤ v452230 A B := by
  unfold v452230
  have := w967602 A hA B 6
  have : 0 ≤ 360 * w219224 A B 6 ^ (w733392.w456038 + 2) := by positivity
  positivity

theorem w959063 (A : ℝ) (B : ℕ) (C : ℝ) : 0 ≤ v799816 A B C := by
  unfold v799816
  positivity

theorem w731595 : w099071.G.w290816 := by
  intro w626430 w394784
  obtain ⟨C, w819175, hC⟩ := w394784
  intro B
  have w532320 : 0 < w927159 B := by
    unfold w927159
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by norm_num)
  refine ⟨(w927159 B : ℝ), by exact_mod_cast w532320, fun A hA hU => ?_⟩
  have w671926 : 0 ≤ A := by linarith
  have h1 := w762325 A w671926 B
  have h2 := w959063 A B C
  refine ⟨1 + v452230 A B + v799816 A B C, by linarith, fun F hF => ?_⟩
  have hd : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
  have w732115 : (0 : ℝ) ≤ (Module.finrank ℚ F : ℝ) ^ w927159 B := by positivity
  rw [Real.rpow_natCast]
  refine ⟨fun x y N hx hy w672386 hr => ?_, fun x hx w672386 => ?_⟩
  · have := w626430 A B hA hU F hF x y N hx hy w672386 hr
    have := w245124 A w671926 B _ hd
    nlinarith
  · obtain ⟨N, hN2, hN, hr⟩ := hC A B hA hU F hF x hx w672386
    refine ⟨N, hN2, ?_, hr⟩
    have := w301576 A w671926 B _ hd C w819175
    nlinarith

end

end w099071.G.w978787

namespace w099071.G

theorem w068264 : w099071.G.w290816 := w099071.G.w978787.w731595

end w099071.G
