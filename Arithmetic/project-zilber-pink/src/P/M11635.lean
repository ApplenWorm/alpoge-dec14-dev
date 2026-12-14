import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M63569
import P.M43129
import P.M98657
import P.M39297
import P.M69570
import P.M20261

namespace v648205
namespace Core
namespace w626129

open Complex Filter Topology Metric

theorem w525628 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : v783835 (fun s => ∏ j ∈ S, F j s)) (σ t : ℝ) (hσ : 1 < σ) :
    ∑ j ∈ S, w591037 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
      ∑ j ∈ S, (w736482 (m j) (a j) (b j) (Q j) ((σ : ℂ) + (t : ℂ) * I) -
        LSeries (c j) ((σ : ℂ) + (t : ℂ) * I)).re := by
  classical
  set P : ℂ → ℂ := fun z => ∏ j ∈ S, F j z with w799076
  have hd : ∀ j ∈ S, Differentiable ℂ (F j) := fun j hj => (hF j hj).1
  have hG : ∀ j ∈ S, w638497 (F j) := fun j hj => (hF j hj).2.1
  have hz : ∀ j ∈ S, ∀ w : ℂ, F j w = 0 → w.re = 1 / 2 := fun j hj => (hF j hj).2.2.1
  have w463900 : ∀ j ∈ S, ∀ w : ℂ, 1 < w.re →
      logDeriv (F j) w = w736482 (m j) (a j) (b j) (Q j) w - LSeries (c j) w :=
    fun j hj => (hF j hj).2.2.2.2.2
  have w513159 : Differentiable ℂ P := by
    intro w
    exact DifferentiableAt.fun_finsetProd (fun j hj => hd j hj w)
  have hPG : w638497 P := w265196 S F hG
  have hPz : ∀ w : ℂ, P w = 0 → w.re = 1 / 2 := by
    intro w hw
    obtain ⟨j, hj, h⟩ := Finset.prod_eq_zero_iff.mp hw
    exact hz j hj w h
  have w713276 : ∀ w : ℂ, w.re ≠ 1 / 2 → P w ≠ 0 := fun w hw h => hw (hPz w h)
  obtain ⟨κ, hκ⟩ := w571869 P w513159 hPG hPz
  have hP2 : P 2 ≠ 0 := w713276 2 (by norm_num)
  have w725415 : {τ : ℝ | P ((1 / 2 : ℂ) + (τ : ℂ) * I) = 0}.Countable := by
    have hinj : Function.Injective (fun τ : ℝ => (1 / 2 : ℂ) + (τ : ℂ) * I) := by
      intro x y hxy
      have := congrArg Complex.im hxy
      simpa using this
    exact (v642739.w778851 P w513159 2 hP2).preimage hinj
  obtain ⟨t₁, ht₁⟩ : ∃ t₁ : ℝ, P ((1 / 2 : ℂ) + (t₁ : ℂ) * I) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply Cardinal.not_countable_real
    refine w725415.mono ?_
    intro τ _
    exact hcon τ
  have w336326 : κ = 0 := by
    have h1 := hκ _ ht₁
    rw [w750613 P w513159 hsym t₁ ht₁] at h1
    have h2 : w591037 P (fun ρ => (((1 / 2 : ℂ) + (t₁ : ℂ) * I).re - 1 / 2) /
        ‖((1 / 2 : ℂ) + (t₁ : ℂ) * I) - ρ‖ ^ 2) = 0 := by
      unfold w591037
      simp
    linarith
  set z : ℂ := (σ : ℂ) + (t : ℂ) * I with w080598
  have w019762 : z.re = σ := by simp [w080598]
  have w164261 : ∀ j ∈ S, F j z ≠ 0 := fun j hj h => by
    have := hz j hj z h
    rw [w019762] at this
    linarith
  have w015626 : P z ≠ 0 := w713276 z (by rw [w019762]; linarith)
  have w137697 := hκ z w015626
  rw [w336326, zero_add] at w137697
  have w011886 : logDeriv P z = ∑ j ∈ S, logDeriv (F j) z :=
    logDeriv_fun_prod w164261 (fun j hj => hd j hj z)
  have w963259 : ∀ j ∈ S,
      w591037 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2)) =
        w591037 (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) := by
    intro j hj
    unfold w591037
    refine tsum_congr (fun ρ => ?_)
    have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
    have hn : ‖z - (ρ : ℂ)‖ ^ 2 = (σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, w019762, hρ]
      have w967849 : z.im = t := by simp [w080598]
      rw [w967849]
      ring
    show _ * ((σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + ((ρ : ℂ).im - t) ^ 2)) =
      _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
    rw [hn, w019762]
  have hsum : ∀ j ∈ S, Summable (fun ρ : {ρ : ℂ // F j ρ = 0} =>
      (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) ρ) := by
    intro j hj
    have hδ : 0 < σ - 1 / 2 := by linarith
    set A : ℝ := (1 + ‖z‖) / (σ - 1 / 2) + 1 with hA
    have w671926 : 0 < A := by positivity
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_)
      ((w657000 (F j) (hd j hj) (hG j hj) z (w164261 j hj)).mul_left ((σ - 1 / 2) * A ^ 2))
    · show 0 ≤ _ * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2)
      rw [w019762]
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hδ.le (by positivity))
    · have hρ : (ρ : ℂ).re = 1 / 2 := hz j hj ρ ρ.2
      have w427108 : σ - 1 / 2 ≤ ‖z - (ρ : ℂ)‖ := by
        have h1 := Complex.abs_re_le_norm (z - (ρ : ℂ))
        rw [Complex.sub_re, w019762, hρ, abs_of_pos hδ] at h1
        exact h1
      have w974173 : ‖(ρ : ℂ)‖ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := by
        have : (ρ : ℂ) = z - (z - (ρ : ℂ)) := by ring
        calc ‖(ρ : ℂ)‖ = ‖z - (z - (ρ : ℂ))‖ := by rw [← this]
          _ ≤ ‖z‖ + ‖z - (ρ : ℂ)‖ := norm_sub_le _ _
      have hnz : 0 ≤ ‖(ρ : ℂ)‖ := norm_nonneg _
      have hx1 : 1 ≤ 1 + ‖(ρ : ℂ)‖ := by linarith
      have hx0 : 0 < 1 + ‖(ρ : ℂ)‖ := by linarith
      have w737702 : 1 + ‖(ρ : ℂ)‖ ≤ A * ‖z - (ρ : ℂ)‖ := by
        have h1 : 1 + ‖z‖ ≤ (1 + ‖z‖) / (σ - 1 / 2) * ‖z - (ρ : ℂ)‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          exact mul_le_mul_of_nonneg_left w427108 (by positivity)
        rw [hA, add_mul, one_mul]
        linarith
      have hrp : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
        have := Real.rpow_le_rpow_of_exponent_le hx1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
        rwa [Real.rpow_neg hx0.le, Real.rpow_two] at this
      have hD0 : 0 < ‖z - (ρ : ℂ)‖ := lt_of_lt_of_le hδ w427108
      have hg : (z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2 ≤
          (σ - 1 / 2) * A ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
        rw [w019762, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2 : (1 + ‖(ρ : ℂ)‖) ^ 2 ≤ (A * ‖z - (ρ : ℂ)‖) ^ 2 := pow_le_pow_left₀ hx0.le w737702 2
        have h3 := mul_le_mul_of_nonneg_left h2 hδ.le
        have h4 : (σ - 1 / 2) * (A * ‖z - (ρ : ℂ)‖) ^ 2 =
            (σ - 1 / 2) * A ^ 2 * ‖z - (ρ : ℂ)‖ ^ 2 := by ring
        linarith
      have hN : (0 : ℝ) ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
      have hK0 : 0 ≤ (σ - 1 / 2) * A ^ 2 := by positivity
      show (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * ((z.re - 1 / 2) / ‖z - (ρ : ℂ)‖ ^ 2) ≤
        (σ - 1 / 2) * A ^ 2 *
          ((analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)))
      calc _ ≤ (analyticOrderNatAt (F j) (ρ : ℂ) : ℝ) *
            ((σ - 1 / 2) * A ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left hrp hK0)) hN
        _ = _ := by ring
  calc ∑ j ∈ S, w591037 (F j) (fun ρ => (σ - 1 / 2) / ((σ - 1 / 2) ^ 2 + (ρ.im - t) ^ 2))
      = ∑ j ∈ S, w591037 (F j) (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        Finset.sum_congr rfl w963259
    _ = w591037 P (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) :=
        by
          have w728137 := w972522 S F hd z w164261 (fun ρ => (z.re - 1 / 2) / ‖z - ρ‖ ^ 2) hsum
          rw [← w799076] at w728137
          exact w728137.symm
    _ = (logDeriv P z).re := w137697.symm
    _ = (∑ j ∈ S, logDeriv (F j) z).re := by rw [w011886]
    _ = ∑ j ∈ S, (logDeriv (F j) z).re := Complex.re_sum _ _
    _ = ∑ j ∈ S, (w736482 (m j) (a j) (b j) (Q j) z - LSeries (c j) z).re :=
        Finset.sum_congr rfl (fun j hj => by rw [w463900 j hj z (by rw [w019762]; exact hσ)])

end w626129
end Core
end v648205
