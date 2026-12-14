import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M08201
import P.M39571
import P.M57780
import P.M78285

namespace v648205
namespace Core
namespace v642739

open Complex Filter Topology Metric

theorem w487642 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s : ℂ)
    (hs : F s ≠ 0) :
    HasSum (fun ρ : {ρ : ℂ // F ρ = 0} => -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2))
      (deriv (logDeriv F) s) := by
  classical
  obtain ⟨δ, hδ, w789391⟩ : ∃ δ > 0, ∀ z : ℂ, dist z s < δ → F z ≠ 0 :=
    Metric.eventually_nhds_iff.1 (hF.continuous.continuousAt.eventually_ne hs)
  have w965006 : ∀ ρ : {ρ : ℂ // F ρ = 0}, δ ≤ ‖s - (ρ : ℂ)‖ := by
    intro ρ
    by_contra h
    apply w789391 ρ _ ρ.2
    rw [dist_eq_norm, norm_sub_rev]
    exact not_le.1 h
  obtain ⟨K, hK⟩ := w569128 F hF hG s hs
  have w251857 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
    refine w692158 (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
      (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
    intro R hR T hT
    have key := hK R hR (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
      intro ρ hρ
      rw [Finset.mem_map] at hρ
      obtain ⟨a, ha, rfl⟩ := hρ
      exact ⟨a.2, hT a ha⟩)
    rw [Finset.sum_map] at key
    exact key
  have w163632 : 0 < (1 + ‖s‖) / δ + 1 := by positivity
  have hbound : ∀ ρ : {ρ : ℂ // F ρ = 0},
      ‖-((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2)‖ ≤
        ((1 + ‖s‖) / δ + 1) ^ 2 *
          ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
    intro ρ
    obtain ⟨d, w760176⟩ : ∃ d, d = ‖s - (ρ : ℂ)‖ := ⟨_, rfl⟩
    have hd : δ ≤ d := w760176 ▸ w965006 ρ
    have w372449 : 0 < d := lt_of_lt_of_le hδ hd
    have w123418 : ‖(ρ : ℂ)‖ ≤ ‖s‖ + d := by
      have h0 := norm_sub_norm_le (ρ : ℂ) s
      rw [norm_sub_rev] at h0
      linarith
    have h1 : 1 + ‖(ρ : ℂ)‖ ≤ ((1 + ‖s‖) / δ + 1) * d := by
      have h2 : (1 + ‖s‖) ≤ (1 + ‖s‖) / δ * d := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hd (by positivity)
      nlinarith
    have w986481 : 0 < 1 + ‖(ρ : ℂ)‖ := by positivity
    have w399598 : ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) := by
      have h2 : (1 + ‖(ρ : ℂ)‖) ^ (-(2 : ℝ)) ≤ (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (ρ : ℂ)]) (by norm_num)
      rwa [Real.rpow_neg w986481.le, Real.rpow_two] at h2
    have hinv : (d ^ 2)⁻¹ ≤ ((1 + ‖s‖) / δ + 1) ^ 2 * ((1 + ‖(ρ : ℂ)‖) ^ 2)⁻¹ := by
      have e : (d ^ 2)⁻¹ = ((1 + ‖s‖) / δ + 1) ^ 2 * ((((1 + ‖s‖) / δ + 1) * d) ^ 2)⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 w163632.ne'), one_mul]
      rw [e]
      gcongr
    rw [norm_neg, norm_div, norm_pow, Complex.norm_natCast, div_eq_mul_inv, ← w760176]
    have hn : (0 : ℝ) ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) := Nat.cast_nonneg _
    calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (d ^ 2)⁻¹
        ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) *
            (((1 + ‖s‖) / δ + 1) ^ 2 * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
          gcongr
          exact hinv.trans (by gcongr)
      _ = _ := by ring
  have w654999 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2)) :=
    Summable.of_norm_bounded (w251857.mul_left _) hbound
  have w296595 := w654999.hasSum
  let T : ℕ → Finset ℂ := fun n => (w042751 F hF s hs s n).toFinset
  have hT : ∀ n ρ, ρ ∈ T n ↔ F ρ = 0 ∧ ‖ρ - s‖ ≤ n := fun n ρ => by simp [T]
  let u : ℕ → Finset {ρ : ℂ // F ρ = 0} := fun n => (T n).subtype (fun z => F z = 0)
  have w662184 : Monotone u := by
    intro m n hmn ρ hρ
    simp only [u, Finset.mem_subtype] at hρ ⊢
    rw [hT] at hρ ⊢
    exact ⟨hρ.1, hρ.2.trans (by exact_mod_cast hmn)⟩
  have w958871 : Tendsto u atTop atTop := by
    apply tendsto_atTop_finset_of_monotone w662184
    intro ρ
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(ρ : ℂ) - s‖
    refine ⟨n, ?_⟩
    simp only [u, Finset.mem_subtype]
    rw [hT]
    exact ⟨ρ.2, hn⟩
  have w675487 : ∀ n, ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2) =
      -∑ ρ ∈ T n, (analyticOrderNatAt F ρ : ℂ) / (s - ρ) ^ 2 := by
    intro n
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_subtype_of_mem (fun z => -((analyticOrderNatAt F z : ℂ) / (s - z) ^ 2))
      (fun z hz => ((hT n z).1 hz).1)
  have w305252 : Tendsto (fun n => ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2))
      atTop (𝓝 (∑' ρ : {ρ : ℂ // F ρ = 0}, -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (s - ρ) ^ 2))) :=
    (show Tendsto (fun v : Finset {ρ : ℂ // F ρ = 0} =>
        ∑ b ∈ v, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2)) atTop _ from w296595).comp w958871
  have w602443 : Tendsto (fun n => ∑ b ∈ u n, -((analyticOrderNatAt F (b : ℂ) : ℂ) / (s - b) ^ 2))
      atTop (𝓝 (deriv (logDeriv F) s)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R₀, hR₀⟩ := w956690 F hF hG s hs (ε / 2) (by positivity)
    refine ⟨⌈R₀⌉₊, fun n hn => ?_⟩
    have hR : R₀ ≤ (n : ℝ) := (Nat.le_ceil R₀).trans (by exact_mod_cast hn)
    have key := hR₀ n hR (T n) (hT n)
    rw [dist_eq_norm, w675487, show ∀ a b : ℂ, -a - b = -(b + a) from fun a b => by ring, norm_neg]
    linarith
  rw [← tendsto_nhds_unique w305252 w602443]
  exact w296595

end v642739
end Core
end v648205
