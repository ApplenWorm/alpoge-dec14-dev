module

public import P.M82095
public import P.M29208
import P.M47649
import P.M31519

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

namespace w484680

theorem w931433 (σ : G) (s : ℂ) (pj : ℕ × ℕ) :
    w150584 sh σ s pj = (w539749 sh σ pj : ℂ) * (pj.1 : ℂ) ^ (-((pj.2 : ℂ) * s)) := by
  unfold w150584 w539749
  split_ifs with hp
  · congr
  · simp

theorem w594446 (n m : ℕ) (s : ℂ) :
    (n : ℂ) ^ (-((m : ℂ) * s)) = (((n : ℝ) ^ m : ℝ) : ℂ) ^ (-s) := by
  rw [show -((m : ℂ) * s) = (m : ℂ) * (-s) by ring, Complex.natCast_cpow_natCast_mul]
  congr 1
  norm_cast

theorem w765654 (σ : G) (t : ℝ) (pj : ℕ × ℕ) :
    ‖w150584 sh σ (2 + t * I) pj‖ = ‖w150584 sh σ 2 pj‖ := by
  rw [w931433, w931433, norm_mul, norm_mul]
  rcases Nat.eq_zero_or_pos pj.1 with h0 | hp0
  · by_cases hc : w539749 sh σ pj = 0
    · simp [hc]
    · have w713276 : ¬ (pj.1.Prime ∧ 1 ≤ pj.2) := fun hp => hp.1.ne_zero h0
      exact absurd (by unfold w539749; exact if_neg w713276) hc
  · rw [Complex.norm_natCast_cpow_of_pos hp0, Complex.norm_natCast_cpow_of_pos hp0]
    congr 2
    simp

theorem w507694 (D : v478720 sh) (σ : G) :
    Summable fun pj : ℕ × ℕ => ‖w150584 sh σ 2 pj‖ :=
  summable_norm_iff.2 (D.w930249 σ 2 (by norm_num)).summable

theorem w693657 (σ : G) (pj : ℕ × ℕ) :
    Measurable fun t : ℝ => w150584 sh σ (2 + t * I) pj := by
  simp only [w931433]
  exact measurable_const.mul (measurable_const.pow
    (by fun_prop : Continuous fun t : ℝ => -((pj.2 : ℂ) * (2 + (t : ℂ) * I))).measurable)

theorem w574850 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (t : ℝ) :
    ‖w519685 ξ h (2 + t * I)‖ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h * (1 + t ^ 2)⁻¹ := by
  have w795422 : (2 + t * I : ℂ).re = 2 := by simp
  have hle := w212926 hξ hh (s := 2 + t * I) (by rw [w795422]; norm_num)
  rw [w795422] at hle
  have w158765 : ‖(2 + t * I : ℂ)‖ ^ 2 = 4 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have hb2 : ‖(2 + t * I + 1 : ℂ)‖ ^ 2 = 9 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have ha0 : 0 ≤ ‖(2 + t * I : ℂ)‖ := norm_nonneg _
  have w055743 : 0 ≤ ‖(2 + t * I + 1 : ℂ)‖ := norm_nonneg _
  have hab : ‖(2 + t * I : ℂ)‖ ≤ ‖(2 + t * I + 1 : ℂ)‖ := by nlinarith
  have w812807 : 1 + t ^ 2 ≤ ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hab ha0]
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hX : 0 ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h := by positivity
  calc ‖w519685 ξ h (2 + t * I)‖
      ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / (h * ‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := hle
    _ = 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (‖(2 + t * I : ℂ)‖ * ‖(2 + t * I + 1 : ℂ)‖) := by
      rw [mul_assoc, div_mul_eq_div_div]
    _ ≤ 2 * (ξ + h) ^ ((2 : ℝ) + 1) / h / (1 + t ^ 2) := div_le_div_of_nonneg_left hX hpos w812807
    _ = _ := div_eq_mul_inv _ _

theorem w439785 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Continuous fun t : ℝ => w519685 ξ h (2 + t * I) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hd := w192789 hξ hh (s := 2 + t * I) (by norm_num)
  exact hd.continuousAt.comp (f := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)

theorem w884744 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    Integrable fun t : ℝ => w519685 ξ h (2 + t * I) :=
  Integrable.mono' (integrable_inv_one_add_sq.const_mul (2 * (ξ + h) ^ ((2 : ℝ) + 1) / h))
    (w439785 hξ hh).aestronglyMeasurable
    (ae_of_all _ fun t => w574850 hξ hh t)

theorem w508602 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (σ : G) (pj : ℕ × ℕ) :
    1 / (2 * Real.pi) * ∫ t : ℝ, w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I) =
      ((w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ) := by
  by_cases hp : pj.1.Prime ∧ 1 ≤ pj.2
  · have hx : 0 < (pj.1 : ℝ) ^ pj.2 := pow_pos (Nat.cast_pos.2 hp.1.pos) _
    have e : ∀ t : ℝ, w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I) =
        (w539749 sh σ pj : ℂ) *
          (w519685 ξ h (2 + t * I) * (((pj.1 : ℝ) ^ pj.2 : ℝ) : ℂ) ^ (-(2 + t * I))) := by
      intro t
      rw [w931433, w594446]
      ring
    have w109547 := w975106 hξ hh (two_pos : (0 : ℝ) < 2) hx
    simp only [Complex.ofReal_ofNat] at w109547
    simp_rw [e]
    rw [integral_const_mul, show ∀ a b c : ℂ, a * (b * c) = b * (a * c) from fun a b c => by ring, w109547]
    push_cast
    ring
  · have h0 : w539749 sh σ pj = 0 := by unfold w539749; exact if_neg hp
    have e : ∀ t : ℝ, w150584 sh σ (2 + t * I) pj = 0 := fun t => by rw [w931433, h0]; simp
    simp [e, h0]

end w484680

theorem v478720.w127724 (D : v478720 sh) (w800729 : w883580.w909312 sh) (σ : G) {ξ h : ℝ}
    (hξ : 0 < ξ) (hh : 0 < h) :
    HasSum (fun pj : ℕ × ℕ => ((w539749 sh σ pj * w970857 ξ h ((pj.1 : ℝ) ^ pj.2) : ℝ) : ℂ))
      (1 / (2 * Real.pi) * ∫ t : ℝ, D.w327473 σ ξ h (2 + t * I)) := by
  have hW := w484680.w884744 hξ hh
  have hnorm : ∀ (pj : ℕ × ℕ) (t : ℝ),
      ‖w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I)‖ =
        ‖w150584 sh σ 2 pj‖ * ‖w519685 ξ h (2 + t * I)‖ := by
    intro pj t
    rw [norm_mul, w484680.w765654]
  have hint : ∀ pj : ℕ × ℕ,
      Integrable fun t : ℝ => w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I) := by
    intro pj
    refine Integrable.mono' (hW.norm.const_mul ‖w150584 sh σ 2 pj‖) ?_
      (ae_of_all _ fun t => (hnorm pj t).le)
    exact (w484680.w693657 σ pj).aestronglyMeasurable.mul hW.aestronglyMeasurable
  have hsum : Summable fun pj : ℕ × ℕ =>
      ∫ t : ℝ, ‖w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I)‖ := by
    have e : (fun pj : ℕ × ℕ =>
        ∫ t : ℝ, ‖w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I)‖) =
          fun pj => ‖w150584 sh σ 2 pj‖ * ∫ t : ℝ, ‖w519685 ξ h (2 + t * I)‖ := by
      funext pj
      simp_rw [hnorm]
      exact integral_const_mul _ _
    rw [e]
    exact (w484680.w507694 D σ).mul_right _
  have hS := hasSum_integral_of_summable_integral_norm hint hsum
  have w167635 : ∀ t : ℝ, ∑' pj : ℕ × ℕ, w150584 sh σ (2 + t * I) pj * w519685 ξ h (2 + t * I) =
      D.w327473 σ ξ h (2 + t * I) := by
    intro t
    have hs := D.w930249 σ (2 + t * I) (by norm_num)
    rw [tsum_mul_right, hs.tsum_eq]
    simp only [v478720.w327473, logDeriv_apply]
  simp_rw [w167635] at hS
  convert hS.mul_left (1 / (2 * (Real.pi : ℂ))) using 1
  funext pj
  exact (w484680.w508602 hξ hh σ pj).symm

end w920300
