module

public import P.M28907

@[expose] public section

open Bornology Real intervalIntegral
noncomputable section
namespace w357961.v174784.w826420

theorem w693780 (p : v297605) (a b : ℝ) :
    ∫ θ in a..b, w295566 θ p = p 0 * (sin b - sin a) + p 1 * (cos a - cos b) := by
  unfold w295566
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), integral_const_mul, integral_const_mul, integral_cos,
    integral_sin]

theorem w853985 (p : v297605) : ∫ θ in (0 : ℝ)..2 * π, w295566 θ p = 0 := by
  simp [w693780]

theorem w463726 (p : v297605) : ∫ θ in (0 : ℝ)..π, w295566 θ p = 2 * p 1 := by
  rw [w693780]; simp; ring

theorem w775317 (p : v297605) : ∫ θ in π..2 * π, w295566 θ p = -(2 * p 1) := by
  rw [w693780]; simp; ring

theorem w038958 (d : v297605) : ∃ φ : ℝ, ∀ θ, w295566 θ d = ‖d‖ * sin (θ - φ) := by
  let z : ℂ := ⟨d 1, -d 0⟩
  have hz : ‖z‖ = ‖d‖ := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, w845169]
    congr 1
    simp only [z]; ring
  refine ⟨z.arg, fun θ => ?_⟩
  have h1 : ‖d‖ * cos z.arg = d 1 := hz ▸ Complex.norm_mul_cos_arg z
  have h2 : ‖d‖ * sin z.arg = -d 0 := hz ▸ Complex.norm_mul_sin_arg z
  rw [sin_sub, w295566]
  linear_combination -sin θ * h1 + cos θ * h2

theorem w932294 (d : v297605) (a : ℝ) : ∫ θ in a..a + π, |w295566 θ d| = 2 * ‖d‖ := by
  obtain ⟨φ, hφ⟩ := w038958 d
  have hper : Function.Periodic (fun θ => |w295566 θ d|) π := fun θ => by
    simp only [w579733, abs_neg]
  rw [hper.intervalIntegral_add_eq a φ]
  have w963259 : ∫ θ in φ..φ + π, |w295566 θ d| = ∫ θ in φ..φ + π, ‖d‖ * sin (θ - φ) := by
    refine integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hθ
    simp only [hφ]
    exact abs_of_nonneg (mul_nonneg (norm_nonneg d)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])))
  rw [w963259, integral_const_mul, integral_comp_sub_right (fun x => sin x) φ, integral_sin]
  simp; ring

theorem w808915 (p q : v297605) (a : ℝ) :
    ∫ θ in a..a + π, max (w295566 θ p) (w295566 θ q) =
      -((p 0 + q 0) * sin a) + (p 1 + q 1) * cos a + dist p q := by
  have hmax : ∀ θ, max (w295566 θ p) (w295566 θ q) = (w295566 θ (p + q) + |w295566 θ (p - q)|) / 2 := fun θ => by
    rw [w781505, w491865]
    rcases le_total (w295566 θ p) (w295566 θ q) with h | h
    · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.2 h)]; ring
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.2 h)]; ring
  simp only [hmax]
  rw [intervalIntegral.integral_div, integral_add ((w214060 _).intervalIntegrable _ _)
    ((w214060 _).abs.intervalIntegrable _ _), w932294, w693780, dist_eq_norm,
    sin_add_pi, cos_add_pi, PiLp.add_apply, PiLp.add_apply]
  ring

theorem w636647 (p q : v297605) :
    ∫ θ in (0 : ℝ)..2 * π, max (w295566 θ p) (w295566 θ q) = 2 * dist p q := by
  have hc : Continuous fun θ => max (w295566 θ p) (w295566 θ q) :=
    (w214060 p).max (w214060 q)
  have h1 := w808915 p q 0
  have h2 := w808915 p q π
  rw [zero_add] at h1
  rw [two_mul π, ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 π) (hc.intervalIntegrable _ _), h1, h2]
  simp; ring

theorem w795693 {K : Set v297605} (hK : IsBounded K) (a : ℝ) :
    2 * w772680 K = (∫ θ in a..a + π, v928440 K θ) + ∫ θ in a + π..a + π + π, v928440 K θ := by
  have hc := w107125 hK
  have h := (w073624 K).intervalIntegral_add_eq 0 a
  rw [zero_add] at h
  rw [integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _), w772680, h, add_assoc,
    ← two_mul π]
  ring

theorem w767799 {K : Set v297605} (hK : IsBounded K) :
    2 * w772680 K = ∫ θ in (0 : ℝ)..0 + π, (v928440 K θ + v928440 K (θ + π)) := by
  have hc := w107125 hK
  rw [w795693 hK 0, integral_add (hc.intervalIntegrable _ _)
    ((hc.comp' (continuous_add_const π)).intervalIntegrable _ _), integral_comp_add_right (v928440 K) π]

theorem w816378 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ ∈ Set.Icc a b, f θ ≤ g θ) : ∫ θ in a..b, f θ ≤ ∫ θ in a..b, g θ :=
  integral_mono_on hab (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) h

theorem w367564 {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ θ ∈ Set.Icc a b, f θ = g θ) :
    ∫ θ in a..b, f θ = ∫ θ in a..b, g θ :=
  integral_congr fun θ hθ => h θ (Set.uIcc_of_le hab ▸ hθ)

theorem w476637 {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ θ ∈ Set.Icc a b, c ≤ f θ) : (b - a) * c ≤ ∫ θ in a..b, f θ := by
  simpa using w816378 hab continuous_const hf h

theorem w350755 {K K' : Set v297605} (hK : IsBounded K) (hK' : IsBounded K') (p : v297605) (δ : ℝ)
    (h : ∀ θ, v928440 K θ ≤ v928440 K' θ + w295566 θ p + δ) : w772680 K ≤ w772680 K' + π * δ := by
  have hc := w107125 hK'
  have hp := w214060 p
  have hint := w816378 two_pi_pos.le (w107125 hK) ((hc.fun_add hp).fun_add continuous_const)
    fun θ _ => h θ
  rw [integral_add ((hc.fun_add hp).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_add (hc.intervalIntegrable _ _) (hp.intervalIntegrable _ _), w853985,
    intervalIntegral.integral_const, smul_eq_mul] at hint
  unfold w772680
  linarith

theorem w078337 {A B C D : Set v297605} (hA : IsBounded A) (hB : IsBounded B) (hC : IsBounded C)
    (hD : IsBounded D) (h : ∀ θ, v928440 A θ - v928440 B θ ≤ v928440 C θ - v928440 D θ) : w772680 A - w772680 B ≤ w772680 C - w772680 D := by
  have hint := w816378 two_pi_pos.le ((w107125 hA).fun_sub (w107125 hB))
    ((w107125 hC).fun_sub (w107125 hD)) fun θ _ => h θ
  rw [integral_sub ((w107125 hA).intervalIntegrable _ _) ((w107125 hB).intervalIntegrable _ _),
    integral_sub ((w107125 hC).intervalIntegrable _ _) ((w107125 hD).intervalIntegrable _ _)] at hint
  unfold w772680
  linarith

end w357961.v174784.w826420
