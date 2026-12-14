module
public import Mathlib
public import P.M83637

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580.w175431

theorem w441557 {T : ℝ} (hT : 100 ≤ T) :
    3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T) := by
  have w404670 : 0 < T := by linarith
  set t := T⁻¹ with ht
  have w846707 : 0 < t := inv_pos.mpr w404670
  have w421401 : T * t = 1 := mul_inv_cancel₀ w404670.ne'
  have w038255 : t ≤ 1 / 100 := by
    rw [ht, one_div]; exact inv_anti₀ (by norm_num) hT
  have w833424 : t ≤ 1 := by linarith
  have w638318 : (T ^ 20)⁻¹ = t ^ 20 := (inv_pow T 20).symm
  have w988032 : (T ^ 40)⁻¹ = t ^ 40 := (inv_pow T 40).symm
  have hf : w176568 (2 * (T ^ 40)⁻¹) (2 * T) ≤ 3 * t ^ 10 := by
    rw [w988032]
    have w560937 : t ^ 40 ≤ t := by
      simpa using pow_le_pow_of_le_one w846707.le w833424 (by norm_num : 1 ≤ 40)
    have w164070 : t ^ 19 ≤ t := by
      simpa using pow_le_pow_of_le_one w846707.le w833424 (by norm_num : 1 ≤ 19)
    apply w101608 (by positivity) (by positivity) (by linarith)
    · rw [← pow_mul]
    · have hs : t ^ 20 ≤ √(2 * t ^ 40) := by
        rw [show t ^ 40 = (t ^ 20) ^ 2 by ring]
        calc t ^ 20 = √((t ^ 20) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ √(2 * (t ^ 20) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_pos w846707 20])
      have e : 2 * t ^ 40 * (2 * T) = 4 * t ^ 19 * t ^ 20 * (T * t) := by ring
      rw [e, w421401]
      have : 4 * t ^ 19 ≤ 1 := by linarith
      have w739633 : 0 ≤ t ^ 20 := by positivity
      nlinarith
  have w029106 : 0 ≤ w176568 (2 * (T ^ 40)⁻¹) (2 * T) := Real.sqrt_nonneg _
  have hc1 : T ^ 3 ≤ (⌈T ^ 3⌉₊ : ℝ) := Nat.le_ceil _
  have w009678 : (⌈T ^ 3⌉₊ : ℝ) < T ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
  have w828013 : 1 ≤ T ^ 3 := one_le_pow₀ (by linarith)
  push_cast
  have w404854 : 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * t ^ 2 := by
    calc 4 * (2 * T) / (2 * (⌈T ^ 3⌉₊ : ℝ)) ≤ 4 * (2 * T) / (2 * T ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 4 * t ^ 2 := by rw [ht]; field_simp
  have w569343 : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T)) ≤
      80 * t ^ 16 + 480 * t ^ 6 := by
    have hA : 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) ≤ 80 * T ^ 4 := by nlinarith
    have hB : (T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T) ≤ t ^ 20 + 6 * t ^ 10 := by
      rw [w638318]; linarith
    have hB0 : 0 ≤ (T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T) := by positivity
    calc 10 * (2 * (⌈T ^ 3⌉₊ : ℝ)) * (2 * T) * ((T ^ 20)⁻¹ + 2 * w176568 (2 * (T ^ 40)⁻¹) (2 * T))
        ≤ 80 * T ^ 4 * (t ^ 20 + 6 * t ^ 10) := mul_le_mul hA hB hB0 (by positivity)
      _ = 80 * t ^ 16 * (T * t) ^ 4 + 480 * t ^ 6 * (T * t) ^ 4 := by ring
      _ = 80 * t ^ 16 + 480 * t ^ 6 := by rw [w421401]; ring
  have w911673 : t ^ 6 ≤ t ^ 2 * (1 / 100) ^ 4 := by
    rw [show t ^ 6 = t ^ 2 * t ^ 4 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ w846707.le w038255 4) (by positivity)
  have w306891 : t ^ 16 ≤ t ^ 6 := pow_le_pow_of_le_one w846707.le w833424 (by norm_num)
  have w739633 : t ^ 20 ≤ t ^ 6 := pow_le_pow_of_le_one w846707.le w833424 (by norm_num)
  have h2 : t ^ 2 ≤ t * (1 / 100) := by rw [sq]; exact mul_le_mul_of_nonneg_left w038255 w846707.le
  have hq : 1 / (4 * T) = t / 4 := by rw [ht]; field_simp
  rw [hq]
  linarith [w638318]

theorem w778984 {Ps : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) :
    ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2 := by
  have hcard : (Ps.card : ℝ) ≤ T + 1 := by
    have h1 : Ps.card ≤ (Finset.range (⌊T⌋₊ + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ))
      · intro P hP
        simp only [Finset.coe_range, Set.mem_Iio]
        have := Nat.le_floor (hPs P hP)
        omega
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Finset.card_range] at h1
    have h2 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ T + 1 := by
      push_cast; linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ T)]
    exact le_trans (by exact_mod_cast h1) h2
  have hle : ∀ P ∈ Ps, Real.log P ≤ T := by
    intro P hP
    have hP0 : (0 : ℝ) < P := by exact_mod_cast P.2.pos
    calc Real.log P ≤ Real.log T := Real.log_le_log hP0 (hPs P hP)
      _ ≤ T - 1 := Real.log_le_sub_one_of_pos (by linarith)
      _ ≤ T := by linarith
  calc ∑ P ∈ Ps, Real.log P ≤ Ps.card • T := Finset.sum_le_card_nsmul _ _ _ hle
    _ = Ps.card * T := nsmul_eq_mul _ _
    _ ≤ (T + 1) * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ ≤ 2 * T ^ 2 := by nlinarith

end w883580.w175431
