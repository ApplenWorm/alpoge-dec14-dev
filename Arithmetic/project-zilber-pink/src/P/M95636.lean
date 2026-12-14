import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M58424
import P.M22806
import P.M11933
import P.M82118
import P.M15934
import P.M67717

namespace v648205
namespace w122608

open Complex

private lemma w774428 (T : ℝ) (hT : 1 ≤ T) (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2) ≤
      2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have h2 : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have h1 : ‖ρ‖ = √(1 / 4 + ρ.im ^ 2) := by
    rw [← h2, Real.sqrt_sq (norm_nonneg _)]
  rw [h2, h1]
  have hk := w220723 T (2 * T) ρ.im hT le_rfl
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd : (9 / 4 + ρ.im ^ 2) ≠ 0 := by positivity
  have hd' : ((3 / 2) ^ 2 + ρ.im ^ 2 : ℝ) ≠ 0 := by positivity
  have e : 12 / (Real.pi * (9 / 4 + ρ.im ^ 2)) =
      8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
    field_simp; ring
  linarith

private lemma w098559 (T γ : ℝ) (hT : 1 ≤ T) :
    (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)) ≤ (2 * T - 1) * (1 / (1 + γ ^ 2)) := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 : ℝ)) (b := 2 * T)
    (C := 1 / (1 + γ ^ 2)) (f := fun α : ℝ => 1 / (α ^ 2 + γ ^ 2)) (by
      intro x hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx1 : 1 < x := hx.1
      have hpos : 0 < x ^ 2 + γ ^ 2 := by positivity
      rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith)
  rw [abs_of_nonneg (by linarith)] at h
  calc (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2))
      ≤ ‖∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2)‖ := Real.le_norm_self _
    _ ≤ 1 / (1 + γ ^ 2) * (2 * T - 1) := h
    _ = (2 * T - 1) * (1 / (1 + γ ^ 2)) := by ring

private lemma w971921 (T γ : ℝ) (hT : 1 ≤ T) :
    0 ≤ ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + γ ^ 2) :=
  intervalIntegral.integral_nonneg (by linarith) (fun u _ => by positivity)

private lemma w343892 (α γ : ℝ) (hα : 1 ≤ α) :
    α / (α ^ 2 + γ ^ 2) ≤ α * (1 / (1 + γ ^ 2)) := by
  rw [div_eq_mul_one_div]
  have : 0 < 1 + γ ^ 2 := by positivity
  gcongr
  nlinarith

private lemma w846487 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : Core.w638497 F)
    (hz : ∀ s : ℂ, F s = 0 → s.re = 1 / 2) (T : ℝ) (hT : 1 ≤ T) :
    Core.w591037 F (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.w591037 F (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.w591037 F (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.w591037 F (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
  have hs := w858281 F hF hG hz
  have hw : ∀ ρ : {ρ : ℂ // F ρ = 0}, (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) :=
    fun ρ => Nat.cast_nonneg _
  have w532320 : ∀ (β γ : ℝ), 0 < β → 0 ≤ β / (β ^ 2 + γ ^ 2) := fun β γ hβ => by positivity
  have w237090 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} => (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
      ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (w971921 T _ hT))
      (fun ρ => ?_) (hs.mul_left (2 * T - 1))
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((2 * T - 1) * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (w098559 T _ hT) (hw ρ)
      _ = _ := by ring
  have w821985 : ∀ β : ℝ, 1 ≤ β → Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β / (β ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro β hβ
    refine Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (w532320 β _ (by linarith)))
      (fun ρ => ?_) (hs.mul_left β)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (β * (1 / (1 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left (w343892 β _ hβ) (hw ρ)
      _ = _ := by ring
  have s1 := w821985 (3 / 2) (by norm_num)
  have s2 := w821985 (2 * T) (by linarith)
  have w053502 := ((w237090.mul_left (2 / Real.pi)).add (s1.mul_left (8 / Real.pi))).add
    (s2.mul_left (4 / Real.pi))
  have hle : ∀ ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2) ≤
        2 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
          8 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2))) +
          4 / Real.pi * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro ρ
    have h := w774428 T hT ρ (hz ρ ρ.2)
    calc _ ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
          (2 / Real.pi * (∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + (ρ : ℂ).im ^ 2)) +
            8 / Real.pi * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) +
            4 / Real.pi * ((2 * T) / ((2 * T) ^ 2 + (ρ : ℂ).im ^ 2))) :=
          mul_le_mul_of_nonneg_left h (hw ρ)
      _ = _ := by ring
  have w404670 : 0 ≤ T := by linarith
  have sg : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * min (1 / ‖(ρ : ℂ)‖) (T / ‖(ρ : ℂ)‖ ^ 2)) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (hw ρ) (le_min (by positivity) (by positivity)))
      hle w053502
  unfold Core.w591037
  calc _ ≤ _ := Summable.tsum_le_tsum hle sg w053502
    _ = _ := by
      rw [Summable.tsum_add ((w237090.mul_left _).add (s1.mul_left _)) (s2.mul_left _),
        Summable.tsum_add (w237090.mul_left _) (s1.mul_left _), tsum_mul_left, tsum_mul_left,
        tsum_mul_left]

theorem w173389 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, Core.w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : Core.v783835 (fun s => ∏ j ∈ S, F j s)) (T : ℝ) (hT : 1 ≤ T) :
    ∑ j ∈ S, Core.w591037 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      w486558 (∑ j ∈ S, Real.log (Q j)) (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) (∑ j ∈ S, (m j : ℝ)) T := by
  have key : ∀ j ∈ S, Core.w591037 (F j) (fun ρ => min (1 / ‖ρ‖) (T / ‖ρ‖ ^ 2)) ≤
      2 / Real.pi * Core.w591037 (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.w591037 (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.w591037 (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
    intro j hj
    obtain ⟨hd, hG, hz, -⟩ := hF j hj
    exact w846487 (F j) hd hG hz T hT
  have hI := w012632 S F c m a b Q hF hsym (2 * T) (by linarith)
  have h1 := w608261 S F c m a b Q hF hsym (3 / 2) (by norm_num)
  have h2 := w608261 S F c m a b Q hF hsym (2 * T) (by linarith)
  have v1 := w237885 (1 / 2 + 3 / 2) (by norm_num)
  have v2 := w237885 (1 / 2 + 2 * T) (by linarith)
  have hπ : 0 < Real.pi := Real.pi_pos
  have w463900 : Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) ≤ 0 :=
    Real.log_nonpos (by positivity) (by rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three])
  have hA : (0 : ℝ) ≤ ∑ j ∈ S, ((a j + b j : ℕ) : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have hM : (0 : ℝ) ≤ ∑ j ∈ S, (m j : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  have e1 : (1 / (3 / 2 + 1 / 2) + 1 / (3 / 2 - 1 / 2) : ℝ) = 3 / 2 := by norm_num
  rw [e1] at h1
  have hA1 := mul_le_mul_of_nonneg_left
    (show Real.log ((3 / 2 + 3 / 2) / (2 * Real.pi)) / 2 + w618128 (1 / 2 + 3 / 2) ≤ 3 / 2 by linarith) hA
  have hA2 := mul_le_mul_of_nonneg_left
    (show Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + w618128 (1 / 2 + 2 * T) ≤
      Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10 by linarith) hA
  have w747348 := mul_le_mul_of_nonneg_left hI (le_of_lt (div_pos two_pos hπ))
  have c2 : (∑ j ∈ S, Core.w591037 (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 + 3 / 2 * (∑ j ∈ S, (m j : ℝ)) +
        3 / 2 * (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) := by linarith
  have w915672 : (∑ j ∈ S, Core.w591037 (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) ≤
      (∑ j ∈ S, Real.log (Q j)) / 2 +
        (∑ j ∈ S, (m j : ℝ)) * (1 / (2 * T + 1 / 2) + 1 / (2 * T - 1 / 2)) +
        (∑ j ∈ S, ((a j + b j : ℕ) : ℝ)) *
          (Real.log ((2 * T + 3 / 2) / (2 * Real.pi)) / 2 + 11 / 10) := by linarith
  have w583709 := mul_le_mul_of_nonneg_left c2 (le_of_lt (div_pos (by norm_num : (0:ℝ) < 8) hπ))
  have w462446 := mul_le_mul_of_nonneg_left w915672 (le_of_lt (div_pos (by norm_num : (0:ℝ) < 4) hπ))
  calc _ ≤ ∑ j ∈ S, (2 / Real.pi * Core.w591037 (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * Core.w591037 (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * Core.w591037 (F j) (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2))) :=
        Finset.sum_le_sum key
    _ = 2 / Real.pi * ∑ j ∈ S, Core.w591037 (F j)
          (fun ρ => ∫ α in (1 : ℝ)..(2 * T), 1 / (α ^ 2 + ρ.im ^ 2)) +
        8 / Real.pi * ∑ j ∈ S, Core.w591037 (F j) (fun ρ => (3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) +
        4 / Real.pi * ∑ j ∈ S, Core.w591037 (F j)
          (fun ρ => (2 * T) / ((2 * T) ^ 2 + ρ.im ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
          Finset.mul_sum]
    _ ≤ _ := by
        unfold w486558
        linarith

end w122608
end v648205
