module

public import P.M28907

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace w357961.v174784.w826420

private theorem v303878 {K : Set v297605} (hK : IsBounded K) (a b : ℝ) :
    IntervalIntegrable (v928440 K) MeasureTheory.volume a b :=
  (w107125 hK).intervalIntegrable a b

theorem w816378 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (hg : Continuous g) (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) :
    ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem w367564 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr (Set.uIcc_of_le hab ▸ h)

theorem w476637 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using w816378 hab continuous_const hf h

theorem w693780 (p : v297605) (a b : ℝ) :
    ∫ θ in a..b, w295566 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  simp only [w295566]
  rw [integral_add (intervalIntegrable_cos.const_mul _) (intervalIntegrable_sin.const_mul _)]
  simp only [integral_const_mul, integral_cos, integral_sin]

theorem w853985 (p : v297605) : ∫ θ in (0 : ℝ)..2 * π, w295566 θ p = 0 := by
  simp [w693780]

theorem w463726 (p : v297605) : ∫ θ in (0 : ℝ)..π, w295566 θ p = 2 * p 1 := by
  rw [w693780]; norm_num; ring

theorem w775317 (p : v297605) : ∫ θ in π..2 * π, w295566 θ p = -(2 * p 1) := by
  rw [w693780]; norm_num; ring

theorem w038958 (d : v297605) : ∃ φ : ℝ, ∀ θ, w295566 θ d = ‖d‖ * sin (θ - φ) := by
  have hz : ‖(⟨d 1, -d 0⟩ : ℂ)‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, w845169]; ring_nf
  refine ⟨Complex.arg ⟨d 1, -d 0⟩, fun θ => ?_⟩
  have h1 := Complex.norm_mul_cos_arg ⟨d 1, -d 0⟩
  have h2 := Complex.norm_mul_sin_arg ⟨d 1, -d 0⟩
  rw [hz] at h1 h2
  rw [sin_sub, w295566]
  linear_combination -(sin θ) * h1 + cos θ * h2

theorem w932294 (d : v297605) (a : ℝ) : ∫ θ in a..a + π, |w295566 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := w038958 d
  have hper : Function.Periodic (fun θ => |w295566 θ d|) π := fun θ => by simp [w579733]
  rw [hper.intervalIntegral_add_eq a φ, w367564 (le_add_of_nonneg_right pi_pos.le)
    (g := fun θ => ‖d‖ * sin (θ - φ)) fun θ hθ => by
      rw [hφ, abs_of_nonneg (mul_nonneg (norm_nonneg _)
        (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.2 hθ.1) (by linarith [hθ.2])))],
    integral_const_mul, integral_comp_sub_right sin]
  simp [integral_sin]; ring

theorem w808915 (p q : v297605) (a : ℝ) :
    ∫ θ in a..a + π, max (w295566 θ p) (w295566 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have h : ∀ θ, max (w295566 θ p) (w295566 θ q) =
      (w295566 θ (p + q) + |w295566 θ (p - q)|) / 2 := fun θ => by
    rw [w781505, w491865]; grind
  simp only [h]
  rw [integral_div, integral_add ((w214060 _).intervalIntegrable _ _)
    ((w214060 _).abs.intervalIntegrable _ _), w693780, w932294,
    dist_eq_norm]
  simp [sin_add_pi, cos_add_pi]; ring

theorem w636647 (p q : v297605) :
    ∫ θ in (0 : ℝ)..2 * π, max (w295566 θ p) (w295566 θ q) = 2 * dist p q := by
  have hc := ((w214060 p).max (w214060 q)).intervalIntegrable
    (μ := MeasureTheory.volume)
  have h0 := w808915 p q 0
  have h1 := w808915 p q π
  rw [zero_add] at h0
  rw [← two_mul] at h1
  rw [← integral_add_adjacent_intervals (hc 0 π) (hc π (2 * π)), h0, h1]
  simp; ring

theorem w795693 {K : Set v297605} (hK : IsBounded K) (a : ℝ) :
    2 * w772680 K = (∫ θ in a..a + π, v928440 K θ) + ∫ θ in a + π..a + π + π, v928440 K θ := by
  rw [integral_add_adjacent_intervals (v303878 hK _ _) (v303878 hK _ _),
    add_assoc, ← two_mul, ← (w073624 K).intervalIntegral_add_eq 0 a, zero_add, w772680]
  ring

theorem w767799 {K : Set v297605} (hK : IsBounded K) :
    2 * w772680 K = ∫ θ in (0 : ℝ)..0 + π, (v928440 K θ + v928440 K (θ + π)) := by
  have hc := w107125 hK
  rw [integral_add (g := fun θ => v928440 K (θ + π)) (v303878 hK _ _)
    ((hc.comp (continuous_add_const π)).intervalIntegrable _ _),
    integral_comp_add_right (v928440 K), w795693 hK 0]

theorem w350755 {K K' : Set v297605} (hK : IsBounded K) (hK' : IsBounded K') (p : v297605)
    (δ : ℝ) (h : ∀ θ, v928440 K θ ≤ v928440 K' θ + w295566 θ p + δ) : w772680 K ≤ w772680 K' + π * δ := by
  have hd := (w214060 p).intervalIntegrable (μ := MeasureTheory.volume)
  have := w816378 (a := 0) (b := 2 * π) (by positivity) (w107125 hK)
    (((w107125 hK').add (w214060 p)).add continuous_const) fun θ _ => h θ
  simp only [Pi.add_apply] at this
  rw [integral_add ((v303878 hK' _ _).add (hd _ _)) intervalIntegrable_const,
    integral_add (v303878 hK' _ _) (hd _ _), w853985, integral_const] at this
  simp only [w772680, smul_eq_mul] at this ⊢
  linarith

theorem w078337 {A B C D : Set v297605} (hA : IsBounded A) (hB : IsBounded B)
    (hC : IsBounded C) (hD : IsBounded D) (h : ∀ θ, v928440 A θ - v928440 B θ ≤ v928440 C θ - v928440 D θ) :
    w772680 A - w772680 B ≤ w772680 C - w772680 D := by
  have := w816378 (a := 0) (b := 2 * π) (by positivity)
    ((w107125 hA).sub (w107125 hB)) ((w107125 hC).sub (w107125 hD))
    fun θ _ => h θ
  simp only [Pi.sub_apply] at this
  rw [integral_sub (v303878 hA _ _) (v303878 hB _ _), integral_sub (v303878 hC _ _) (v303878 hD _ _)] at this
  simp only [w772680]
  linarith

end w357961.v174784.w826420
