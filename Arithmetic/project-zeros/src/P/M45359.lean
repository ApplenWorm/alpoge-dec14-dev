module
public import P.M42569

@[expose] public section

noncomputable section

namespace w920300.v468098.w167928.w777880
namespace Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w077645 : T ^ (1 / 1000 : ℝ) = s ^ 100 := by rw [b.w181625]; norm_num
theorem w726881 : T ^ (1 / 2000 : ℝ) = s ^ 50 := by rw [b.w181625]; norm_num
theorem w649996 : T ^ (1 / 4000 : ℝ) = s ^ 25 := by rw [b.w181625]; norm_num

theorem w654594 {U z M' : ℝ} (w721042 : T ^ (1 / 1000 : ℝ) / 32 ≤ U) (w315701 : U ≤ T ^ (1 / 1000 : ℝ) / 2)
    (hz : z ≤ w743383) (hM' : M' ≤ Θ) :
    3 * (n : ℝ) * Real.log Y ≤ T ^ (1 / 2000 : ℝ) ∧ U + 30 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      z + 20 * Real.log T + T ^ (1 / 2000 : ℝ) ≤ U ∧ Real.log h ≤ T ^ (1 / 4000 : ℝ) ∧
      3 * (n : ℝ) * Real.log Y + 2 * T ^ (1 / 4000 : ℝ) + 40 * Real.log T ≤ T ^ (1 / 1000 : ℝ) ∧
      M' ≤ T ^ (1 / 100000 : ℝ) ∧ 3 * (n : ℝ) * Real.log Y ≤ w743383 ^ 2 := by
  rw [b.w077645] at w721042 w315701 ⊢
  rw [b.w726881, b.w649996, ← b.w284802]
  have w981415 := b.w370372
  have hL := b.w458771
  have w796717 := b.w625377
  have w101576 := b.w183412
  have w155282 : Θ ^ 2 ≤ s := b.w803538 (by norm_num)
  have w650868 : Θ ^ 1 ≤ s := b.w803538 (by norm_num)
  have hs := b.w325827
  have w502008 : s ≤ s ^ 50 := b.w106891 (by norm_num)
  have w429335 : s ≤ s ^ 25 := b.w106891 (by norm_num)
  have w058858 : s ^ 100 = s ^ 50 * s ^ 50 := by ring
  have w517908 : s ^ 100 = s ^ 25 * s ^ 75 := by ring
  have w970321 : 100 * s ≤ s ^ 75 := b.w853340 (by norm_num)
  have w738298 : 100 * s ≤ s ^ 50 := b.w853340 (by norm_num)
  have hsq : 43 * Θ ≤ s := by nlinarith
  have hlh : Real.log h ≤ w743383 := b.w107826.trans b.w528980
  have p1 : 100 * s ^ 50 ≤ s ^ 100 := by rw [w058858]; nlinarith
  have p2 : 100 * s ^ 25 ≤ s ^ 100 := by rw [w517908]; nlinarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem v818318 {R o rr r M z w296332 ρ : ℝ} (w221876 : 0 ≤ R) (w199998 : R ≤ Θ) (w116903 : 0 ≤ o) (w122121 : o ≤ 1) (w942115 : 0 ≤ rr)
    (w227885 : rr ≤ w743383) (hr1 : 1 ≤ r) (hrn : r ≤ n) (hM1 : 1 ≤ M) (w812362 : M ≤ Θ) (w333658 : 0 ≤ z) (hz : z ≤ w743383)
    (w624850 : |w296332| ≤ K) (hρ : ρ = rr + 2 * r) :
    w296332 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + w296332 * Real.sqrt (rr + 1) * (o + 1) ≤
        12 * K * Θ ^ 4 ∧
      w296332 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) ≤ T ∧ 1 ≤ ρ ∧ ρ ≤ 3 * Θ := by
  have w796717 := b.w625377
  have w101576 := b.w183412
  have hΘ := b.w076532
  have hL := b.w458771
  have w831488 := b.w606607
  have hn := b.w804391
  have hK := b.w178812
  have w574062 := b.w052124
  have w896916 : Real.sqrt (M * z + 1) ≤ M * z + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ M) w333658]
  have w886000 : Real.sqrt (rr + 1) ≤ rr + 1 := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have w229801 : M * z ≤ Θ * Θ := mul_le_mul w812362 (hz.trans w101576) w333658 (by linarith)
  have hP0 : 0 ≤ R + 1 + Real.sqrt (M * z + 1) * Real.log T := by positivity
  have hP : R + 1 + Real.sqrt (M * z + 1) * Real.log T ≤ 4 * Θ ^ 3 := by
    have h1 : Real.sqrt (M * z + 1) * Real.log T ≤ (Θ * Θ + 1) * Θ :=
      mul_le_mul (w896916.trans (by linarith)) (hL.trans w101576) (by linarith) (by positivity)
    nlinarith
  have w307765 : 0 ≤ Real.sqrt (rr + 1) * (o + 1) := by positivity
  have hQ : Real.sqrt (rr + 1) * (o + 1) ≤ 4 * Θ := by
    have := mul_le_mul (w886000.trans (by linarith : rr + 1 ≤ 2 * Θ)) (by linarith : o + 1 ≤ 2) (by linarith)
      (by linarith)
    linarith
  have w367731 : rr + 1 ≤ 2 * Θ := by linarith
  have w653026 : 1 ≤ ρ := by rw [hρ]; linarith
  have w600184 : ρ ≤ 3 * Θ := by
    rw [hρ]; have : (r : ℝ) ≤ w743383 := hrn.trans hn
    linarith
  have hX := mul_le_mul hP w367731 (by linarith) (by positivity)
  have w181456 : w296332 ≤ K := (le_abs_self w296332).trans w624850
  refine ⟨?_, ?_, w653026, w600184⟩
  · have e1 : w296332 * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + w296332 * Real.sqrt (rr + 1) * (o + 1) =
        w296332 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) := by ring
    rw [e1]
    have h0 : 0 ≤ (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1) := by
      positivity
    calc w296332 * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1))
        ≤ K * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) + Real.sqrt (rr + 1) * (o + 1)) :=
          mul_le_mul_of_nonneg_right w181456 h0
      _ ≤ K * (4 * Θ ^ 3 * (2 * Θ) + 4 * Θ) := by gcongr
      _ ≤ 12 * K * Θ ^ 4 := by nlinarith [pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ Θ) (by norm_num : 1 ≤ 4)]
  · have e1 : w296332 * ρ * (R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1) =
        w296332 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := by ring
    rw [e1]
    have h0 : 0 ≤ ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)) := by positivity
    have w911673 : Θ ^ 7 ≤ T := (b.w803538 (by norm_num)).trans b.w927737
    calc w296332 * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1)))
        ≤ K * (ρ * ((R + 1 + Real.sqrt (M * z + 1) * Real.log T) * (rr + 1))) := mul_le_mul_of_nonneg_right w181456 h0
      _ ≤ Θ * (3 * Θ * (4 * Θ ^ 3 * (2 * Θ))) := by gcongr
      _ = 24 * Θ ^ 6 := by ring
      _ ≤ Θ ^ 7 := by nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 6]
      _ ≤ T := w911673

theorem v227764 {A ρ : ℝ} (w653026 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (hA : A ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 2) :
    (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 ∧ (⌈A⌉₊ : ℝ) ≤ h * T := by
  have hh := b.w398418
  have hK := b.w178812
  have w574062 := b.w052124
  have hΘ := b.w076532
  have h1 : (⌈A⌉₊ : ℝ) ≤ 7 / 5 * h * ρ * (12 * K * Θ ^ 4) + 3 := by
    rcases le_or_gt A 0 with w671926 | w671926
    · rw [Nat.ceil_eq_zero.mpr w671926]; push_cast
      have h0 : 0 ≤ h * ρ * (K * Θ ^ 4) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by positivity))
      nlinarith
    · linarith [Nat.ceil_lt_add_one w671926.le]
  refine ⟨h1, h1.trans ?_⟩
  have h7 : Θ ^ 7 ≤ T := (b.w803538 (by norm_num)).trans b.w927737
  have h2 : 7 / 5 * ρ * (12 * K * Θ ^ 4) + 3 ≤ Θ ^ 7 := by
    have : 7 / 5 * ρ * (12 * K * Θ ^ 4) ≤ 7 / 5 * (3 * Θ) * (12 * Θ * Θ ^ 4) := by gcongr
    have w586233 : Θ ^ 7 = Θ * Θ ^ 6 := by ring
    have w911673 : 1 ≤ Θ ^ 6 := one_le_pow₀ (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hΘ (by positivity : (0:ℝ) ≤ Θ ^ 6)]
  nlinarith [mul_le_mul_of_nonneg_left (h2.trans h7) (by linarith : (0:ℝ) ≤ h)]

end Base

namespace Base

variable {T h Y w743383 Θ η s c K : ℝ} {n : ℕ} (b : Base T h Y w743383 Θ η s c K n)
include b

theorem w660734 {ρ rr D : ℝ} (w653026 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Θ) (w942115 : 0 ≤ rr) (w227885 : rr ≤ w743383) (hD0 : 0 ≤ D)
    (hD : D ≤ h * Θ) : ρ * (rr + 1) ^ 2 * D ≤ h * T ^ 2 / 10 ^ 10 := by
  have hΘ := b.w076532
  have w101576 := b.w183412
  have hh := b.w398418
  have w367731 : rr + 1 ≤ 2 * Θ := by linarith [b.w625377]
  have h1 : ρ * (rr + 1) ^ 2 ≤ 12 * Θ ^ 3 := by
    calc ρ * (rr + 1) ^ 2 ≤ (3 * Θ) * (2 * Θ) ^ 2 := by gcongr
      _ = 12 * Θ ^ 3 := by ring
  have w754179 : Θ ^ 10 ≤ T := (b.w803538 (by norm_num)).trans b.w927737
  have w911673 : (10 : ℝ) ^ 10 * 12 ≤ Θ ^ 6 := by
    calc (10 : ℝ) ^ 10 * 12 ≤ 100 ^ 6 := by norm_num
      _ ≤ Θ ^ 6 := by gcongr
  have h2 : 12 * Θ ^ 4 * 10 ^ 10 ≤ T ^ 2 := by
    have e : Θ ^ 10 = Θ ^ 4 * Θ ^ 6 := by ring
    have h3 : Θ ^ 10 * Θ ^ 10 ≤ T * T := mul_le_mul w754179 w754179 (by positivity) (by linarith [b.w487912])
    have h4 : 12 * Θ ^ 4 * 10 ^ 10 ≤ Θ ^ 10 := by
      rw [e]; nlinarith [pow_pos (by linarith : (0:ℝ) < Θ) 4]
    have h5 : Θ ^ 10 ≤ Θ ^ 10 * Θ ^ 10 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith
  have h0 : 0 ≤ ρ * (rr + 1) ^ 2 := by positivity
  calc ρ * (rr + 1) ^ 2 * D ≤ 12 * Θ ^ 3 * (h * Θ) := mul_le_mul h1 hD hD0 (by positivity)
    _ = h * (12 * Θ ^ 4 * 10 ^ 10) / 10 ^ 10 := by ring
    _ ≤ h * T ^ 2 / 10 ^ 10 := by gcongr

theorem w310956 {z : ℝ} (hz : z ≤ w743383) :
    z ≤ T ^ (1 / 1000 : ℝ) ∧ z + 2 * (n : ℝ) * Real.log 2 ≤ T ^ (1 / 1000 : ℝ) := by
  rw [b.w077645]
  have hn := b.w804391
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hΘ := b.w076532
  have w101576 := b.w183412
  have h2 : Θ ^ 2 ≤ s := b.w803538 (by norm_num)
  have w715732 : s ≤ s ^ 100 := b.w106891 (by norm_num)
  have hn2 : 2 * (n : ℝ) * Real.log 2 ≤ 2 * w743383 := by
    have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 2 * n)
    linarith
  constructor <;> nlinarith

theorem w726619 {C : ℝ} {E : ℕ} (hC : |C| ≤ K) (hE : 2 * n ≤ E) : T ^ C ≤ (2 : ℝ) ^ E := by
  refine b.w035432 ?_
  have hl : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have w745764 : (2 * n : ℝ) ≤ E := by exact_mod_cast hE
  have h1 : C * Real.log T ≤ K * Real.log T :=
    mul_le_mul_of_nonneg_right ((le_abs_self C).trans hC) (by linarith [b.w606607])
  have h2 := mul_le_mul w745764 hl (by norm_num) (by positivity)
  linarith [b.w363519]

theorem w581635 {M' z : ℝ} (w759163 : 0 ≤ M') (hM' : M' ≤ Θ) (w333658 : 0 ≤ z) (hz : z ≤ w743383) :
    M' * z ≤ T ^ (1 / 1000 : ℝ) ∧ M' * z ≤ T ^ (1 / 2000 : ℝ) := by
  rw [b.w077645, b.w726881]
  have h1 : M' * z ≤ Θ * Θ := mul_le_mul hM' (hz.trans b.w183412) w333658 (by linarith [b.w076532])
  have h2 : Θ ^ 2 ≤ s := b.w803538 (by norm_num)
  have e : Θ ^ 2 = Θ * Θ := by ring
  exact ⟨by nlinarith [b.w106891 (k := 100) (by norm_num)], by nlinarith [b.w106891 (k := 50) (by norm_num)]⟩

end Base

end w920300.v468098.w167928.w777880
