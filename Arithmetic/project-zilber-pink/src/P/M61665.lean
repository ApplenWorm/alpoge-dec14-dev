module
public import P.M30483
public import P.M05796
public import P.M42796
public import P.M92514
public import P.M30471

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w178017 L)

private theorem w792749 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 5)
    (hK : 1 ≤ K * t ^ 4) (hΛ : t ^ 20 ≤ Λ) : H / (K * Λ) ≤ 1 / 10 := by
  have w846707 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have hK0 : 0 < K := by
    by_contra hk
    push_neg at hk
    have : K * t ^ 4 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (pow_nonneg w846707.le 4)
    linarith
  have w306891 : t ^ 16 ≤ K * Λ := by
    calc t ^ 16 = 1 * t ^ 16 := by ring
      _ ≤ (K * t ^ 4) * t ^ 16 := mul_le_mul_of_nonneg_right hK (pow_nonneg w846707.le 16)
      _ = K * t ^ 20 := by ring
      _ ≤ K * Λ := mul_le_mul_of_nonneg_left hΛ hK0.le
  have w206190 : (10 : ℝ) ^ 17 ≤ t ^ 11 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 11)
  have w377287 : c * t ^ 5 ≤ 10 ^ 16 * t ^ 5 := mul_le_mul_of_nonneg_right hc (pow_nonneg w846707.le 5)
  have w007448 : 0 < K * Λ := lt_of_lt_of_le (pow_pos w846707 16) w306891
  rw [div_le_iff₀ w007448]
  have : 10 ^ 16 * t ^ 5 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 5 * 10 = 10 ^ 17 * t ^ 5 := by ring
      _ ≤ t ^ 11 * t ^ 5 := mul_le_mul_of_nonneg_right w206190 (pow_nonneg w846707.le 5)
      _ = t ^ 16 := by ring
  nlinarith

theorem w178017.w207378 (P : Nat.Primes) {x f y z : w.W.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.v040221 P (y ⊞₂ z)) (w.v040221 P y ⊞₂ w.v040221 P z) ≤ c) :
    dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P x ⊞₂ w.v040221 P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.w412318 P _ _) (le_trans (w933315 _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.v040221 P y ⊞₂ w.v040221 P z) (w.v040221 P x ⊞₂ w.v040221 P f) ≤ a + b :=
    le_trans (w933315 _ _ _ _)
      (add_le_add (le_trans (w.w412318 P _ _) hy) (le_trans (w.w412318 P _ _) hz))
  calc dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P x ⊞₂ w.v040221 P f)
      ≤ dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P (y ⊞₂ z)) +
          dist (w.v040221 P (y ⊞₂ z)) (w.v040221 P y ⊞₂ w.v040221 P z) +
          dist (w.v040221 P y ⊞₂ w.v040221 P z) (w.v040221 P x ⊞₂ w.v040221 P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem w178017.w560566 (sc : w883580.w816080) (hω : w.w231743 sc.ω) (hc : w.w809109 ≤ sc.T) {x x' f : w.W.M.F}
    {w358701 w439279 w009972 : ℝ} (hx : w.v090508 x sc.G sc.G sc.e) (hx' : w.v090508 x' sc.G sc.G sc.e) (w029106 : f.v463997 = 0)
    (hf : w.v090508 f w358701 w439279 sc.e) (w282115 : 1 ≤ w358701) (w897961 : w358701 ≤ 10 * (sc.G / sc.e)) (w207255 : 0 ≤ w439279)
    (hBf : w439279 ≤ 3000 * w.w809109 * sc.G)
    (h : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.v040221 P x ⊞₂ w.v040221 P f) (w.v040221 P x' ⊞₂ w.v040221 P f) ≤ w009972) :
    dist (x ⊞₂ f) (x' ⊞₂ f) ≤ w009972 + 20 * sc.e := by
  have he : 0 < sc.e := sc.w126749
  have hT : 100 ≤ sc.T := sc.w487912
  have w743664 : sc.T ≤ sc.G := sc.w935568
  have w251178 : sc.e ≤ 1 / sc.T := sc.w174030
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans w251178 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT w743664
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.w659948
  obtain ⟨t, w467053⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← w467053] at hΛ
  have w590255 : w358701 ≤ 10 * t := by rw [w467053]; exact w897961
  have w449538 : t * sc.e = sc.G := by rw [w467053, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [w467053, le_div_iff₀ he]; nlinarith
  have w112793 : sc.G ≤ t := by rw [w467053, le_div_iff₀ he]; nlinarith
  have w038255 : 1 ≤ t * sc.e := by rw [w449538]; linarith
  have w846707 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  obtain ⟨D, w527052⟩ : ∃ D : ℝ, D = (Fintype.card w.D : ℝ) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [w527052]; positivity
  have w058356 : D ≤ w.w809109 := by rw [w527052]; exact w.w284840
  have hc0 : 0 ≤ w.w809109 := le_trans hD0 w058356
  have hct : w.w809109 ≤ t := by linarith
  have w378312 : D ≤ t := le_trans w058356 hct
  have w000344 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg w846707.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have w404545 : t ≤ t ^ 4 := by
    have h1 : (1 : ℝ) ≤ t ^ 3 := one_le_pow₀ (by linarith)
    calc t = t * 1 := by ring
      _ ≤ t * t ^ 3 := mul_le_mul_of_nonneg_left h1 w846707.le
      _ = t ^ 4 := by ring
  have w733471 : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have w079947 : w439279 ≤ 3000 * t ^ 2 := by
    have : w.w809109 * sc.G ≤ t * t := mul_le_mul hct w112793 (by linarith) w846707.le
    nlinarith only [this, hBf]
  obtain ⟨δ, w276276⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [w276276]; positivity
  have hδ1 : δ ≤ 1 := by rw [w276276]; linarith
  have hS1 : sc.G + 2 * δ ≤ 11 * t := by rw [w276276]; linarith
  have w430054 : w358701 + 2 * δ ≤ 11 * t := by rw [w276276]; linarith [w590255]
  obtain ⟨y₁, z₁, hy₁, hz₁, -, -, -, hm₁⟩ := w.w063073 hx hf hδ hS1 w430054
  obtain ⟨y₂, z₂, hy₂, hz₂, -, -, -, hm₂⟩ := w.w063073 hx' hf hδ hS1 w430054
  obtain ⟨K₁, w827518⟩ : ∃ K, K = δ ^ 2 / (8 * (11 * t)) := ⟨_, rfl⟩
  have hK₁ : 0 < K₁ := by rw [w827518]; exact div_pos (pow_pos hδ 2) (by linarith)
  have w489843 : 8 * (11 * t) * K₁ = δ ^ 2 := by rw [w827518]; field_simp
  have hq : 2 * (11 * t) / δ ≤ 2200 * t ^ 2 := by
    rw [div_le_iff₀ hδ, w276276]; nlinarith
  have w439348 : 0 ≤ sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ) := by
    have : 0 ≤ w.w809109 * (11 * t) * (2 * (11 * t) / δ) := by positivity
    linarith
  have hH₁ : D * (sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ)) ≤ 10 ^ 5 * t ^ 5 := by
    have h1 : w.w809109 * (11 * t) * (2 * (11 * t) / δ) ≤ t * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) hq (by positivity) (by positivity)
    have h2 : sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 5 * t ^ 4 := by
      nlinarith only [h1, w112793, w404545, w079947, w733471, w846707]
    calc D * (sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ)) ≤ t * (10 ^ 5 * t ^ 4) :=
          mul_le_mul w378312 h2 w439348 w846707.le
      _ = 10 ^ 5 * t ^ 5 := by ring
  have w158638 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [w827518, w276276, ← w449538]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have w129781 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul w129781 ht (by norm_num) (by positivity)]
  have hs₁ := w792749 ht (by norm_num) hH₁ w158638 hΛ
  have w892596 : sc.ω.w953472 (1 / 2 + D * (sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      D * (sc.G + w439279 + w.w809109 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P (x' ⊞₂ f)) ≤ w009972 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω hω K₁ hK₁
    have m₂ := hm₂ sc.ω hω K₁ hK₁
    rw [← w527052] at m₁ m₂
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [w489843] at hP₁ hP₂
    have d₁ := w.w207378 P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.w207378 P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P (x' ⊞₂ f))
        ≤ dist (w.v040221 P (x ⊞₂ f)) (w.v040221 P x ⊞₂ w.v040221 P f) +
            dist (w.v040221 P x ⊞₂ w.v040221 P f) (w.v040221 P x' ⊞₂ w.v040221 P f) +
            dist (w.v040221 P x' ⊞₂ w.v040221 P f) (w.v040221 P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + w009972 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.v040221 P x' ⊞₂ w.v040221 P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = w009972 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, w149514, hyx⟩ := id hx
  obtain ⟨yx', w678210, hyx'⟩ := id hx'
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := w848870 w w149514 w029106 hf hδ hδ1 w417284 w282115 rfl rfl
  obtain ⟨u', hu', w162899, -⟩ := w848870 w w678210 w029106 hf hδ hδ1 w417284 w282115 rfl rfl
  have hA : w.v090508 (x ⊞₂ f) (2 * (sc.G + w358701 + 4))
      (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.v090508 (x' ⊞₂ f) (2 * (sc.G + w358701 + 4))
      (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add w162899 (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + w358701 + 4 ≤ 12 * t := by linarith [w590255]
  have w654578 : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left w038255 w846707.le
  have w823810 : 0 ≤ Real.log (2 * (sc.G + w358701 + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, w276276]; linarith)
  have w463900 : Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ))
      (by rw [sub_le_iff_le_add, div_le_iff₀ hδ, w276276]; nlinarith only [w654578, hS₂, w846707, he])
  have w954584 : sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ 10 ^ 5 * t ^ 4 := by
    have h1 : w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ t * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul hct hS₂ (by linarith) w846707.le) w463900 w823810 (by positivity)
    nlinarith only [h1, w112793, w404545, w079947, w733471, w846707]
  have w716014 : 2 * (sc.G + w358701 + 4) + 2 * δ ≤ 25 * t := by rw [w276276]; linarith
  obtain ⟨K₃, w559157⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [w559157]; exact div_pos (pow_pos hδ 2) (by linarith)
  have w341487 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [w559157]; field_simp
  have w339513 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, w276276]; linarith only [w654578]
  have w953119 : 0 ≤ (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      w.w809109 * (25 * t) * (2 * (25 * t) / δ) := by
    have h1 : 0 ≤ w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ) :=
      mul_nonneg (mul_nonneg hc0 (by linarith)) w823810
    have h2 : 0 ≤ w.w809109 * (25 * t) * (2 * (25 * t) / δ) := by positivity
    linarith
  have w374471 : D * ((sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      w.w809109 * (25 * t) * (2 * (25 * t) / δ)) ≤ 10 ^ 6 * t ^ 5 := by
    have h1 : w.w809109 * (25 * t) * (2 * (25 * t) / δ) ≤ t * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hct (by linarith)) w339513 (by positivity) (by positivity)
    have h2 : (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
        (sc.G + w439279 + w.w809109 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
        w.w809109 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 6 * t ^ 4 := by
      nlinarith only [h1, w954584, w846707]
    calc _ ≤ t * (10 ^ 6 * t ^ 4) := mul_le_mul w378312 h2 w953119 w846707.le
      _ = 10 ^ 6 * t ^ 5 := by ring
  have w688451 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have w429986 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [w559157, w276276, ← w449538]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul w688451 ht (by norm_num) (by positivity)]
  have hs₃ := w792749 ht (by norm_num) w374471 w429986 hΛ
  have key := w.w761885 hA hA' hδ w716014 w716014 hK₃ sc.ω hω w892596
    (by rw [← w527052]; linarith)
  rw [w341487, Real.sqrt_sq hδ.le] at key
  rw [w276276] at key
  linarith

end w883580.Field.v690086
