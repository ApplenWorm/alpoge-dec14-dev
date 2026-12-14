import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w430837

variable {n : ℕ}

def w928068 (ρ : v506607 n → ℝ) (s : ℝ) (y x : v506607 n) : ℝ := (s ^ (2 * n))⁻¹ * ρ (s⁻¹ • (x - y))

def w592680 (ρ : v506607 n → ℝ) (s : ℝ) (f : v506607 n → ℂ) (y : v506607 n) : ℂ :=
  ∫ x, w928068 ρ s y x • f x

theorem w278070 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (s : ℝ) (y x : v506607 n) :
    0 ≤ w928068 ρ s y x :=
  mul_nonneg (inv_nonneg.2 ((even_two_mul n).pow_nonneg s)) (hρ.2.1 _)

theorem w758947 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {s : ℝ} (hs : 0 < s) {y x : v506607 n}
    (h : s ≤ dist x y) : w928068 ρ s y x = 0 := by
  by_contra w713276
  have h0 : ρ (s⁻¹ • (x - y)) ≠ 0 := fun h0 => w713276 (by simp [w928068, h0])
  have hm := hρ.2.2.1 (subset_tsupport _ h0)
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs] at hm
  rw [dist_eq_norm] at h
  have := (inv_mul_lt_iff₀ hs).1 hm
  linarith

theorem w992250 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (s : ℝ) (y x : v506607 n) :
    w928068 ρ s y x = w928068 ρ s x y := by
  have h := hρ.2.2.2.2 (-1) (s⁻¹ • (x - y)) (by simp)
  rw [neg_one_smul, ← smul_neg, neg_sub] at h
  simp [w928068, h]

theorem w401291 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (s : ℝ) :
    Continuous fun p : v506607 n × v506607 n => w928068 ρ s p.1 p.2 :=
  continuous_const.mul (hρ.1.continuous.comp
    ((continuous_snd.sub continuous_fst).const_smul s⁻¹))

theorem w277117 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) (s : ℝ) :
    ∃ C, ∀ y x, w928068 ρ s y x ≤ C := by
  have hcs : HasCompactSupport ρ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall 0 1) (isClosed_tsupport ρ)
      (hρ.2.2.1.trans ball_subset_closedBall)
  obtain ⟨C, hC⟩ := hρ.1.continuous.bddAbove_range_of_hasCompactSupport hcs
  refine ⟨(s ^ (2 * n))⁻¹ * C, fun y x => ?_⟩
  exact mul_le_mul_of_nonneg_left (hC ⟨_, rfl⟩) (inv_nonneg.2 ((even_two_mul n).pow_nonneg s))

theorem w777410 {ρ : v506607 n → ℝ} {s : ℝ} (hs : 0 < s) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : v506607 n → E) (y : v506607 n) :
    ∫ x, w928068 ρ s y x • f x = ∫ ζ, ρ ζ • f (y + s • ζ) := by
  set G : v506607 n → E := fun w => w928068 ρ s y (y + w) • f (y + w) with hG
  have hfin : Module.finrank ℝ (v506607 n) = 2 * n := by
    rw [Module.finrank_pi_fintype, Complex.finrank_real_complex]; simp [mul_comm]
  have w462571 : 0 < s ^ (2 * n) := pow_pos hs _
  have key : ∀ ζ : v506607 n, ρ ζ • f (y + s • ζ) = (s ^ (2 * n)) • G (s • ζ) := by
    intro ζ
    simp only [hG, w928068, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    rw [← mul_assoc, mul_inv_cancel₀ w462571.ne', one_mul]
  have h1 : ∫ x, w928068 ρ s y x • f x = ∫ w, G w := (integral_add_left_eq_self _ y).symm
  rw [h1, integral_congr_ae (Eventually.of_forall key), integral_smul,
    Measure.integral_comp_smul, hfin, smul_smul, abs_of_pos (inv_pos.2 w462571), mul_inv_cancel₀ w462571.ne',
    one_smul]

theorem w745934 {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {s : ℝ} (hs : 0 < s) (y : v506607 n) :
    ∫ x, w928068 ρ s y x = 1 := by
  have := w777410 (ρ := ρ) hs (fun _ => (1 : ℝ)) y
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hρ.2.2.2.1]

theorem w789819 {ρ : v506607 n → ℝ} (s t : ℝ) (y x : v506607 n) :
    ∫ z, w928068 ρ t y z * w928068 ρ s z x = ∫ z, w928068 ρ s y z * w928068 ρ t z x := by
  rw [← integral_sub_left_eq_self _ volume (y + x)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e1 : y + x - z - y = x - z := by abel
  have e2 : x - (y + x - z) = z - y := by abel
  simp only [w928068, e1, e2]
  ring

end w439130.w772194.w430837
