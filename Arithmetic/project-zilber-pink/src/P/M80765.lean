module
public import P.M65123
public import P.M77118
public import P.M82121
public import P.M51577

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.v690086
open w883580.Field

namespace w178017
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

def w481891 (Y : ℕ) (S : ℝ) : ℕ := ⌊w.w962793 Y * S⁻¹ ^ 200⌋₊

def w617201 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  4 * w692662.w099884 P n N' +
    4 * (Fintype.card w.D : ℝ) * (8 * w.w809109 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N'))

def w094184 (S : ℝ) (P n Y N' : ℕ) : ℝ :=
  2 * w001460 (w.w617201 S P n Y N') (2 * Real.log ((Y : ℝ) * w.w116540 Y N') + 2)

def w190365 (Y : ℕ) (S : ℝ) : ℝ :=
  (Fintype.card w.D : ℝ) * w.w809109 * S⁻¹ ^ 300 * w.w962793 Y / w.w481891 Y S

set_option maxHeartbeats 800000 in
theorem w588998 {S t : ℝ} {k Y N' n P : ℕ} (hS : 100 ≤ S) (hc : w.w809109 ^ 10 ≤ S)
    (hc1 : 100 ≤ w.w809109) (w110546 : 1 ≤ Fintype.card w.D) (hd : (Fintype.card w.D : ℝ) ≤ w.w809109)
    (ht : S ^ (300 * Fintype.card w.D) ≤ t) (hk : S ^ (300 * Fintype.card w.D) ≤ (k : ℝ))
    (hY : ((k : ℝ) * t) ^ (300 * Fintype.card w.D) ≤ Y) (w768970 : Y < P)
    (w362913 : (P : ℝ) ≤ Y * (1 + (S ^ (300 * Fintype.card w.D))⁻¹))
    (hq : (2 * (Y : ℝ)) ^ (n + 6) ≤ (Y : ℝ) * N')
    (hlq : (Fintype.card w.D : ℝ) * Real.log ((Y : ℝ) * N') ≤ S / 2) :
    ((n : ℝ) ≤ S ∧ n * Real.log P ≤ S ∧ 1 ≤ t ∧ 3 ≤ k ∧ (k : ℝ) * t ≤ P ∧ Y ≤ P ∧
      Real.sqrt (2 * Real.log ((Y : ℝ) * w.w116540 Y N')) + 1 ≤ S) ∧
    (1 ≤ w.w481891 Y S ∧ k ≤ w.w481891 Y S ∧ 2 * w.w481891 Y S ^ Fintype.card w.D + k + 1 ≤ P ∧
      3 * w.w809109 ^ 2 * w.w481891 Y S ≤ w.w962793 Y ∧ (2 * w.w809109 ^ 3 * w.w481891 Y S) ^ Fintype.card w.D < P ∧ 2 * w.w809109 * w.w962793 Y ≤ (Y : ℝ) ^ 2 ∧
      (S ^ (300 * Fintype.card w.D))⁻¹ ≤ S⁻¹ ^ 300) ∧
    (2 ≤ Y ∧ 2 ≤ N' ∧ S ^ 5 ≤ (Y : ℝ)) ∧
    (P ^ n ≤ N' ∧ P ^ (n + 1) ≤ Y * N' ∧ 0 ≤ w692662.w099884 P n N' ∧ w692662.w099884 P n N' ≤ 1 / 8 ∧
      w692662.w099884 P n N' ≤ S⁻¹ ^ 20 ∧ 0 ≤ w.w617201 S P n Y N' ∧ w.w617201 S P n Y N' ≤ S⁻¹ ^ 190 ∧
      w.w094184 S P n Y N' ≤ S⁻¹ ^ 70) ∧
    (w692662.w593362 S P n N' ≤ (S⁻¹ ^ 30) ^ 2 / 4 ∧
      (S⁻¹ ^ 30) ^ 2 / 4 + 2 * w.w094184 S P n Y N' + w692662.w759922 S k ≤ (S⁻¹ ^ 30) ^ 2 ∧
      (S⁻¹ ^ 30) ^ 2 ≤ 1 ∧ S⁻¹ ^ 30 ≤ 1) ∧
    (0 ≤ w.w190365 Y S ∧ w.w190365 Y S ≤ S⁻¹ ^ 30) ∧
    (Real.sqrt (10 ^ 6 * S ^ 4 * (S⁻¹ ^ 30 + w.w190365 Y S + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / w.w481891 Y S)) ≤
        S⁻¹ ^ 8 / 2 ∧
      (k : ℝ) * (k + 1) / w.w481891 Y S * (20 * S ^ 2) ≤ S⁻¹ ^ 8 / 2) := by
  have w239445 : w.w481891 Y S = ⌊w.w962793 Y * S⁻¹ ^ 200⌋₊ := rfl
  have w353366 : w.w617201 S P n Y N' = 4 * w692662.w099884 P n N' +
      4 * (Fintype.card w.D : ℝ) * (8 * w.w809109 ^ 7 * S⁻¹ ^ 200 + (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N')) := rfl
  have eη : w.w094184 S P n Y N' = 2 * Real.sqrt (3 * w.w617201 S P n Y N' ^ ((3 : ℝ) / 4) +
      w.w617201 S P n Y N' * (2 * Real.log ((Y : ℝ) * w.w116540 Y N') + 2)) := rfl
  have w112077 : w.w190365 Y S = (Fintype.card w.D : ℝ) * w.w809109 * S⁻¹ ^ 300 * w.w962793 Y / w.w481891 Y S := rfl
  have w717726 : w.w116540 Y N' = (Y * N') ^ Fintype.card w.D / Y := rfl
  have w485201 : w.w962793 Y = (Y : ℝ) ^ ((Fintype.card w.D : ℝ)⁻¹) := by unfold w178017.w962793; rw [one_div]
  generalize w.w094184 S P n Y N' = η at *
  generalize w.w190365 Y S = ζ at *
  generalize w.w617201 S P n Y N' = τ at *
  generalize w.w481891 Y S = H at *
  generalize w.w116540 Y N' = M at *
  generalize w.w962793 Y = r at *
  generalize w.w809109 = c at *
  generalize Fintype.card w.D = d at *
  have hS0 : 0 < S := by linarith
  have hS1 : 1 ≤ S := by linarith
  have w579870 : (1 : ℝ) ≤ d := by exact_mod_cast w110546
  have w994962 : d ≠ 0 := by omega
  have hSd : S ^ 300 ≤ S ^ (300 * d) := pow_le_pow_right₀ hS1 (by omega)
  have ht' : S ^ 300 ≤ t := hSd.trans ht
  have hk' : S ^ 300 ≤ (k : ℝ) := hSd.trans hk
  have w962639 : S ≤ S ^ 300 := le_self_pow₀ hS1 (by norm_num)
  have w578897 : (1 : ℝ) ≤ k := by linarith
  have w038255 : 1 ≤ t := by linarith
  have w240220 : (1 : ℝ) ≤ k * t := one_le_mul_of_one_le_of_one_le w578897 w038255
  have hY' : ((k : ℝ) * t) ^ 300 ≤ Y := (pow_le_pow_right₀ w240220 (by omega)).trans hY
  have w654892 : (S ^ (300 * d))⁻¹ ≤ S⁻¹ ^ 300 := by
    rw [inv_pow]; exact inv_anti₀ (by positivity) hSd
  have w656154 : (P : ℝ) ≤ Y * (1 + S⁻¹ ^ 300) :=
    w362913.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
  have w722820 : (1 : ℝ) ≤ Y := le_trans (one_le_pow₀ w240220) hY'
  have w094685 : (1 : ℝ) ≤ (Y : ℝ) * N' := le_trans (one_le_pow₀ (by linarith)) hq
  have w823810 : 0 ≤ Real.log ((Y : ℝ) * N') := Real.log_nonneg w094685
  have w226118 : Real.log ((Y : ℝ) * N') ≤ S / 2 := le_trans (le_mul_of_one_le_left w823810 w579870) hlq
  obtain ⟨⟨w087246, w105579, w358612, w862949, w343697, w330112, -⟩, -, ⟨w694181, w788955, -, w596454⟩, ⟨w130075, w005733, w795851, w615672, w047093, -, -⟩,
    ⟨w343740, -, w056656, w297694⟩, -, -⟩ := w692662.w515679 hS ht' hk' hY' w768970 w656154 hq w226118
  obtain ⟨u, hu⟩ : ∃ u : ℝ, S⁻¹ = u := ⟨_, rfl⟩
  rw [hu] at w654892 w656154 w047093 w343740 w056656 w297694 w239445 w353366 w112077 ⊢
  have w240064 : S * u = 1 := by rw [← hu]; exact mul_inv_cancel₀ hS0.ne'
  have hu0 : 0 < u := by rw [← hu]; exact inv_pos.mpr hS0
  have hu1 : u ≤ 1 / 100 := by nlinarith [mul_le_mul_of_nonneg_right hS hu0.le]
  have key : ∀ a b : ℕ, S ^ a * u ^ (b + a) = u ^ b := fun a b => by
    rw [pow_add, mul_comm (u ^ b), ← mul_assoc, ← mul_pow, w240064, one_pow, one_mul]
  have w138506 : ∀ b : ℕ, S * u ^ (b + 1) = u ^ b := fun b => by
    have := key 1 b; rwa [pow_one] at this
  have w974735 : ∀ m m' : ℕ, m ≤ m' → u ^ m' ≤ u ^ m := fun m m' h =>
    pow_le_pow_of_le_one hu0.le (by linarith) h
  have w826580 : ∀ m : ℕ, u ^ m ≤ 1 := fun m => pow_le_one₀ hu0.le (by linarith)
  have w387345 : ∀ m e : ℕ, u ^ (m + e) ≤ u ^ m * (1 / 100) ^ e := fun m e => by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le hu1 e) (pow_nonneg hu0.le m)
  have hc0 : 0 ≤ c := by linarith
  have w234599 : c ≤ S := (le_self_pow₀ (by linarith) (by norm_num : 10 ≠ 0)).trans hc
  have w317364 : (d : ℝ) ≤ S := hd.trans w234599
  obtain ⟨⟨w747348, w583709, w462446, w810668, w355749, w623347⟩, w119855, w119781, w640354, hr0, w936261⟩ :=
    w299945.v818318 hS hu hc hc1 w110546 ht hk hY w768970 w485201 w239445
  have w597482 : (0 : ℝ) < Y := by linarith
  have w401081 : S ^ 800 * u ^ 800 = 1 := by have := key 800 0; rwa [zero_add, pow_zero] at this
  have w348927 : (k : ℝ) ^ 4 * S ^ 800 * u ^ 800 = (k : ℝ) ^ 4 := by rw [mul_assoc, w401081, mul_one]
  have w762211 := mul_le_mul_of_nonneg_right w119781 (pow_nonneg hu0.le 800)
  have w498202 : (Y : ℝ) < P := by exact_mod_cast w768970
  have hP0 : (0 : ℝ) < P := by linarith
  have hP2 : (P : ℝ) ≤ 2 * Y := by
    have := mul_le_mul_of_nonneg_left (show 1 + u ^ 300 ≤ 2 by linarith [w826580 300]) w597482.le
    linarith
  have w194575 : (1 : ℝ) ≤ 2 * Y := by linarith
  have w190203 : (0 : ℝ) < (Y : ℝ) * N' := by linarith
  have hN : (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) ≤ N' := by
    have e : (2 * (Y : ℝ)) ^ (n + 6) = (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) * Y := by ring
    have hq' := hq; rw [e, mul_comm (Y : ℝ) N'] at hq'
    exact le_of_mul_le_mul_right hq' w597482
  have w110746 : 2 * (Y : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by
    have := le_self_pow₀ w722820 (show 5 ≠ 0 by norm_num); linarith
  have w008945 : (1 : ℝ) ≤ 64 * (Y : ℝ) ^ 5 := by linarith
  have w663397 : (1 : ℝ) ≤ (2 * (Y : ℝ)) ^ n := one_le_pow₀ w194575
  have w773064 : (P : ℝ) ^ n ≤ (2 * (Y : ℝ)) ^ n := pow_le_pow_left₀ hP0.le hP2 n
  have w595136 : (0 : ℝ) < N' := by
    have := le_trans (le_mul_of_one_le_left (by positivity) w663397) hN; linarith
  have w388665 : 1 ≤ (Y : ℝ) * u ^ 1000 := by
    have e : S ^ 1000 * u ^ 1000 = 1 := by have := key 1000 0; rwa [zero_add, pow_zero] at this
    have := mul_le_mul_of_nonneg_right w936261 (pow_nonneg hu0.le 1000)
    linarith
  have w130717 : w692662.w099884 P n N' ≤ u ^ 1000 := by
    unfold w692662.w099884
    rw [div_le_iff₀ w595136]
    have e2 := mul_le_mul w110746 w773064 (by positivity) (by positivity)
    have w694113 := mul_le_mul_of_nonneg_right hN (pow_nonneg hu0.le 1000)
    calc 2 * (P : ℝ) ^ n ≤ 2 * (P : ℝ) ^ n * (Y * u ^ 1000) :=
          le_mul_of_one_le_right (by positivity) w388665
      _ = 2 * Y * P ^ n * u ^ 1000 := by ring
      _ ≤ 64 * Y ^ 5 * (2 * Y) ^ n * u ^ 1000 := mul_le_mul_of_nonneg_right e2 (by positivity)
      _ ≤ u ^ 1000 * N' := by linarith
  have w238992 : (P : ℝ) ^ (n + 1) / ((Y : ℝ) * N') ≤ u ^ 1000 := by
    rw [div_le_iff₀ w190203]
    have e1 : (P : ℝ) ^ (n + 1) ≤ (2 * (Y : ℝ)) ^ n * (64 * (Y : ℝ) ^ 5) := by
      rw [pow_succ]
      exact mul_le_mul w773064 (by linarith) (by positivity) (by positivity)
    have w033666 := mul_le_mul_of_nonneg_left w388665 w595136.le
    linarith
  have w625586 : Y * M ≤ (Y * N') ^ d := by rw [w717726]; exact Nat.mul_div_le _ _
  have w260099 : Real.log ((Y : ℝ) * M) ≤ S / 2 := by
    have hc' : (Y : ℝ) * M ≤ ((Y : ℝ) * N') ^ d := by exact_mod_cast w625586
    rcases (show (0 : ℝ) ≤ Y * M by positivity).eq_or_lt with h0 | hpos
    · rw [← h0, Real.log_zero]; linarith
    · calc Real.log ((Y : ℝ) * M) ≤ Real.log (((Y : ℝ) * N') ^ d) := Real.log_le_log hpos hc'
        _ = d * Real.log ((Y : ℝ) * N') := Real.log_pow _ _
        _ ≤ S / 2 := hlq
  obtain ⟨w551961, w957119, hη⟩ := w299945.w991761 hS hu hc hc1 hd w795851 w130717 (by positivity) w238992 w260099 w353366 eη
  have hki : (k : ℝ)⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) hk'
  have hti : t⁻¹ ≤ u ^ 300 := by
    rw [← hu, inv_pow]; exact inv_anti₀ (pow_pos hS0 300) ht'
  have w686919 : w692662.w759922 S k ≤ 20 * u ^ 298 := by
    unfold w692662.w759922
    have e : S ^ 2 * u ^ 300 = u ^ 298 := key 2 298
    have := mul_le_mul_of_nonneg_left hki (sq_nonneg S)
    linarith
  have w396909 : 0 ≤ ζ := by
    rw [w112077]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hc0)
      (pow_nonneg hu0.le _)) hr0) (Nat.cast_nonneg _)
  have hζ : ζ ≤ u ^ 30 := by
    rw [w112077, div_le_iff₀ (by linarith)]
    have hdc : (d : ℝ) * c ≤ S ^ 2 := by rw [sq]; exact mul_le_mul w317364 w234599 hc0 hS0.le
    have w911058 : (d : ℝ) * c * u ^ 100 ≤ u ^ 98 := by
      have := mul_le_mul_of_nonneg_right hdc (pow_nonneg hu0.le 100)
      have e : S ^ 2 * u ^ 100 = u ^ 98 := key 2 98
      linarith
    have e1 : (d : ℝ) * c * u ^ 300 * r = ((d : ℝ) * c * u ^ 100) * (r * u ^ 200) := by ring
    have e2 := mul_le_mul w911058 w640354 (mul_nonneg hr0 (pow_nonneg hu0.le _)) (pow_nonneg hu0.le _)
    have w694113 := w974735 31 98 (by norm_num)
    have w033666 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := w387345 30 1
    have w574061 : 2 * u ^ 98 * H ≤ u ^ 30 * H :=
      mul_le_mul_of_nonneg_right (by have := pow_pos hu0 30; linarith) (by linarith)
    rw [e1]; linarith
  have w809222 : (k : ℝ) ^ 3 / H ≤ 2 * u ^ 800 := by
    rw [div_le_iff₀ (by linarith)]
    have w694113 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ w578897 (by norm_num)
    linarith
  have w179759 : Real.sqrt (10 ^ 6 * S ^ 4 * (u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H)) ≤
      u ^ 8 / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsum : u ^ 30 + ζ + (k : ℝ)⁻¹ + t⁻¹ + (k : ℝ) ^ 3 / H ≤ 3 * u ^ 30 := by
      have e1 := w974735 31 300 (by norm_num)
      have e2 := w974735 31 800 (by norm_num)
      have w694113 : u ^ 31 ≤ u ^ 30 * (1 / 100) ^ 1 := w387345 30 1
      have w033666 := pow_pos hu0 30
      linarith
    have e : S ^ 4 * u ^ 30 = u ^ 26 := key 4 26
    have e2 := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 10 ^ 6 * S ^ 4 by positivity)
    have w694113 : u ^ 26 ≤ u ^ 16 * (1 / 100) ^ 10 := w387345 16 10
    have w033666 := pow_pos hu0 16
    have w574061 : (u ^ 8 / 2) ^ 2 = u ^ 16 / 4 := by ring
    rw [w574061]
    linarith
  have w671499 : (k : ℝ) * (k + 1) / H * (20 * S ^ 2) ≤ u ^ 8 / 2 := by
    have w058584 : (k : ℝ) * (k + 1) / H ≤ 4 * u ^ 800 := by
      rw [div_le_iff₀ (by linarith)]
      have w694113 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ w578897 (by norm_num)
      have w033666 : (k : ℝ) ≤ (k : ℝ) ^ 2 := le_self_pow₀ w578897 (by norm_num)
      linarith
    have e : S ^ 2 * u ^ 800 = u ^ 798 := key 2 798
    have e1 := mul_le_mul_of_nonneg_right w058584 (show (0 : ℝ) ≤ 20 * S ^ 2 by positivity)
    have e2 := w974735 10 798 (by norm_num)
    have w694113 : u ^ 10 ≤ u ^ 8 * (1 / 100) ^ 2 := w387345 8 2
    have w033666 := pow_pos hu0 8
    linarith
  refine ⟨⟨w087246, w105579, w358612, w862949, w343697, w330112, ?_⟩, ⟨w747348, w583709, w462446, w810668, w355749, w623347, w654892⟩, ⟨w694181, w788955, w596454⟩,
    ⟨w130075, w005733, w795851, w615672, w047093, w551961, w957119, ?_⟩, ⟨w343740, ?_, w056656, w297694⟩, ⟨w396909, hζ⟩, w179759, w671499⟩
  · have e : Real.sqrt (2 * Real.log ((Y : ℝ) * M)) ≤ S - 1 := by
      rw [Real.sqrt_le_iff]
      have e1 : (S - 1) ^ 2 - S = (S - 3) * S + 1 := by ring
      have e2 : 0 ≤ (S - 3) * S := mul_nonneg (by linarith) hS0.le
      exact ⟨by linarith, by linarith⟩
    linarith
  · have e : u ^ 73 ≤ u ^ 70 * (1 / 100) ^ 3 := w387345 70 3; have := pow_pos hu0 70
    linarith
  · have e1 := w974735 61 73 (by norm_num)
    have e2 := w974735 61 298 (by norm_num)
    have w694113 : u ^ 61 ≤ u ^ 60 * (1 / 100) ^ 1 := w387345 60 1
    have w574061 : (u ^ 30) ^ 2 = u ^ 60 := by ring
    have w727708 := pow_pos hu0 60
    rw [w574061]
    linarith

end w178017

end w883580.Field.v690086
