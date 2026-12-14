module
public import P.M24752
public import P.M30227
public import P.M11466

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w357961.w903466

theorem w968767 {t c H K Λ : ℝ} (ht : 10 ^ 4 ≤ t) (hc : c ≤ 10 ^ 16) (hH : H ≤ c * t ^ 3)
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
  have h13 : (10 : ℝ) ^ 17 ≤ t ^ 13 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 13)
  have hc3 : c * t ^ 3 ≤ 10 ^ 16 * t ^ 3 := mul_le_mul_of_nonneg_right hc (pow_nonneg w846707.le 3)
  have w007448 : 0 < K * Λ := lt_of_lt_of_le (pow_pos w846707 16) w306891
  rw [div_le_iff₀ w007448]
  have : 10 ^ 16 * t ^ 3 * 10 ≤ t ^ 16 := by
    calc 10 ^ 16 * t ^ 3 * 10 = 10 ^ 17 * t ^ 3 := by ring
      _ ≤ t ^ 13 * t ^ 3 := mul_le_mul_of_nonneg_right h13 (pow_nonneg w846707.le 3)
      _ = t ^ 16 := by ring
  nlinarith

variable (w : w178017)

theorem w178017.w207378 (P : Nat.Primes) {x f y z : w.A.M.F} {a b c : ℝ} (hy : dist y x ≤ a)
    (hz : dist z f ≤ b) (hd : dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) ≤ c) :
    dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P x ⊞₂ w.A.w420401 P f) ≤ 2 * (a + b) + c := by
  have h1 : dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P (y ⊞₂ z)) ≤ a + b := by
    refine le_trans (w.w429674 P _ _) (le_trans (w933315 _ _ _ _) ?_)
    rw [dist_comm x, dist_comm f]
    exact add_le_add hy hz
  have h3 : dist (w.A.w420401 P y ⊞₂ w.A.w420401 P z) (w.A.w420401 P x ⊞₂ w.A.w420401 P f) ≤ a + b :=
    le_trans (w933315 _ _ _ _)
      (add_le_add (le_trans (w.w429674 P _ _) hy) (le_trans (w.w429674 P _ _) hz))
  calc dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P x ⊞₂ w.A.w420401 P f)
      ≤ dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P (y ⊞₂ z)) +
          dist (w.A.w420401 P (y ⊞₂ z)) (w.A.w420401 P y ⊞₂ w.A.w420401 P z) +
          dist (w.A.w420401 P y ⊞₂ w.A.w420401 P z) (w.A.w420401 P x ⊞₂ w.A.w420401 P f) := dist_triangle4 _ _ _ _
    _ ≤ (a + b) + c + (a + b) := by gcongr
    _ = 2 * (a + b) + c := by ring

theorem w178017.w560566 (sc : w816080) {x x' f : w.A.M.F} {w358701 w439279 w009972 : ℝ}
    (hx : w.v090508 x sc.G sc.G sc.e) (hx' : w.v090508 x' sc.G sc.G sc.e) (w029106 : f.v463997 = 0)
    (hf : w.v090508 f w358701 w439279 sc.e) (w282115 : 1 ≤ w358701) (w897961 : w358701 ≤ 10 * (sc.G / sc.e)) (w207255 : 0 ≤ w439279)
    (hBf : w439279 ≤ 3000 * sc.G)
    (h : sc.ω.w953472 (1 / 2) fun P =>
      dist (w.A.w420401 P x ⊞₂ w.A.w420401 P f) (w.A.w420401 P x' ⊞₂ w.A.w420401 P f) ≤ w009972) :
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
  have w842969 : t ≠ 0 := w846707.ne'
  have w000344 : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg w846707.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  obtain ⟨δ, w276276⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [w276276]; positivity
  have w522544 : δ ≠ 0 := hδ.ne'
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
  have hH₁ : sc.G + w439279 + 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have : 2000 * (11 * t) * (2 * (11 * t) / δ) ≤ 2000 * (11 * t) * (2200 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    linarith only [this, w112793, w000344, hBf, w846707]
  have w158638 : 1 ≤ K₁ * t ^ 4 := by
    have : K₁ * t ^ 4 = sc.G ^ 2 * t / 880000 := by
      rw [w827518, w276276, ← w449538]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    have w129781 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
      norm_num at this ⊢; linarith
    linarith only [mul_le_mul w129781 ht (by norm_num) (by positivity)]
  have hs₁ := w968767 ht (by norm_num) hH₁ w158638 hΛ
  have w892596 : sc.ω.w953472 (1 / 2 + (sc.G + w439279 + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ) +
      (sc.G + w439279 + 2000 * (11 * t) * (2 * (11 * t) / δ)) / (K₁ * sc.ω.Λ)) fun P =>
        dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P (x' ⊞₂ f)) ≤ w009972 + 8 * sc.e + 18 * δ := by
    have m₁ := hm₁ sc.ω K₁ hK₁
    have m₂ := hm₂ sc.ω K₁ hK₁
    refine v052466.w953472.mono sc.ω (v052466.w953472.v873474 sc.ω (v052466.w953472.v873474 sc.ω h m₁) m₂)
      (le_of_eq (by ring)) ?_
    rintro P - ⟨⟨hP, hP₁, -⟩, hP₂, -⟩
    rw [w489843] at hP₁ hP₂
    have d₁ := w.w207378 P hy₁ hz₁ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₁; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    have d₂ := w.w207378 P hy₂ hz₂ (c := δ)
      (by have := Real.sqrt_le_sqrt hP₂; rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq hδ.le] at this)
    calc dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P (x' ⊞₂ f))
        ≤ dist (w.A.w420401 P (x ⊞₂ f)) (w.A.w420401 P x ⊞₂ w.A.w420401 P f) +
            dist (w.A.w420401 P x ⊞₂ w.A.w420401 P f) (w.A.w420401 P x' ⊞₂ w.A.w420401 P f) +
            dist (w.A.w420401 P x' ⊞₂ w.A.w420401 P f) (w.A.w420401 P (x' ⊞₂ f)) := dist_triangle4 _ _ _ _
      _ ≤ (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) + w009972 +
            (2 * ((sc.e + 2 * δ) + (sc.e + 2 * δ)) + δ) := by
          rw [dist_comm (w.A.w420401 P x' ⊞₂ w.A.w420401 P f)]
          exact add_le_add (add_le_add d₁ hP) d₂
      _ = w009972 + 8 * sc.e + 18 * δ := by ring
  obtain ⟨yx, w149514, hyx⟩ := id hx
  obtain ⟨yx', w678210, hyx'⟩ := id hx'
  have w417284 : (1 : ℝ) ≤ sc.G := by linarith
  obtain ⟨u, hu, hud, -⟩ := w848870 w w149514 w029106 hf hδ hδ1 w417284 w282115 rfl rfl
  obtain ⟨u', hu', w162899, -⟩ := w848870 w w678210 w029106 hf hδ hδ1 w417284 w282115 rfl rfl
  have hA : w.v090508 (x ⊞₂ f) (2 * (sc.G + w358701 + 4))
      (sc.G + w439279 + 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u, hu, ?_⟩
    calc dist u (x ⊞₂ f) ≤ dist u (yx ⊞₂ f) + dist (yx ⊞₂ f) (x ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx x + dist f f) := add_le_add hud (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hA' : w.v090508 (x' ⊞₂ f) (2 * (sc.G + w358701 + 4))
      (sc.G + w439279 + 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) (2 * sc.e + 8 * δ) := by
    refine ⟨u', hu', ?_⟩
    calc dist u' (x' ⊞₂ f) ≤ dist u' (yx' ⊞₂ f) + dist (yx' ⊞₂ f) (x' ⊞₂ f) := dist_triangle _ _ _
      _ ≤ (sc.e + 8 * δ) + (dist yx' x' + dist f f) := add_le_add w162899 (w933315 _ _ _ _)
      _ ≤ 2 * sc.e + 8 * δ := by rw [dist_self]; linarith
  have hS₂ : sc.G + w358701 + 4 ≤ 12 * t := by linarith [w590255]
  have w385948 : 1 ≤ sc.G + w358701 + 4 := by linarith
  have w654578 : t * 1 ≤ t * (t * sc.e) := mul_le_mul_of_nonneg_left w038255 w846707.le
  have hq₂ : 2 * (sc.G + w358701 + 4) / δ ≤ 2400 * t ^ 2 := by
    rw [div_le_iff₀ hδ, w276276]; linarith only [w654578, hS₂]
  have w823810 : 0 ≤ Real.log (2 * (sc.G + w358701 + 4) / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ, w276276]; linarith)
  have w463900 : Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ 2400 * t ^ 2 :=
    le_trans (Real.log_le_sub_one_of_pos (div_pos (by linarith) hδ)) (by linarith)
  have w954584 : sc.G + w439279 + 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS₂ (by norm_num)) w463900 w823810 (by linarith)
    linarith only [h1, w112793, w000344, hBf, w846707]
  have w716014 : 2 * (sc.G + w358701 + 4) + 2 * δ ≤ 25 * t := by rw [w276276]; linarith
  obtain ⟨K₃, w559157⟩ : ∃ K, K = δ ^ 2 / (8 * (25 * t)) := ⟨_, rfl⟩
  have hK₃ : 0 < K₃ := by rw [w559157]; exact div_pos (pow_pos hδ 2) (by linarith)
  have w341487 : 8 * (25 * t) * K₃ = δ ^ 2 := by rw [w559157]; field_simp
  have w339513 : 2 * (25 * t) / δ ≤ 5000 * t ^ 2 := by
    rw [div_le_iff₀ hδ, w276276]; linarith only [w654578]
  have w374471 : (sc.G + w439279 + 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      (sc.G + w439279 + 2000 * (sc.G + w358701 + 4) * Real.log (2 * (sc.G + w358701 + 4) / δ)) +
      2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 10 ^ 9 * t ^ 3 := by
    have h1 : 2000 * (25 * t) * (2 * (25 * t) / δ) ≤ 2000 * (25 * t) * (5000 * t ^ 2) :=
      mul_le_mul_of_nonneg_left w339513 (by linarith)
    linarith only [h1, w954584, w000344, w846707]
  have w688451 : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hG 2
    norm_num at this ⊢; linarith
  have w429986 : 1 ≤ K₃ * t ^ 4 := by
    have : K₃ * t ^ 4 = sc.G ^ 2 * t / 2000000 := by
      rw [w559157, w276276, ← w449538]; field_simp; ring
    rw [this, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_mul w688451 ht (by norm_num) (by positivity)]
  have hs₃ := w968767 ht (by norm_num) w374471 w429986 hΛ
  have key := w.w761885 hA hA' hδ w716014 w716014 hK₃ sc.ω w892596 (by linarith)
  rw [w341487, Real.sqrt_sq hδ.le] at key
  rw [w276276] at key
  linarith

end w883580
