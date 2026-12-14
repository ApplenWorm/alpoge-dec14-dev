import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M08201
import P.M39571
import P.M57780
import P.M86285

namespace v648205
namespace Core
namespace v642739

open Complex Filter Topology Metric

private lemma w034299 (F : ℂ → ℂ) (hF : Continuous F) (a : ℂ) (ha : F a ≠ 0) :
    ∃ ε > 0, ∀ ρ : ℂ, F ρ = 0 → ε ≤ ‖a - ρ‖ := by
  have hU : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU a ha
  refine ⟨ε, hε, fun ρ hρ => ?_⟩
  by_contra h
  have h' := not_le.mp h
  have hm : ρ ∈ ball a ε := by rw [mem_ball, dist_eq_norm, norm_sub_rev]; exact h'
  exact hball hm hρ

private lemma w506930 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F)
    (s₀ : ℂ) (hs₀ : F s₀ ≠ 0) :
    Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
  obtain ⟨K, hK⟩ := w569128 F hF hG s₀ hs₀
  refine w692158 (fun ρ : {ρ : ℂ // F ρ = 0} => (ρ : ℂ))
    (fun ρ => (analyticOrderNatAt F (ρ : ℂ) : ℝ)) (fun _ => Nat.cast_nonneg _) K ?_
  intro R hR T hT
  have h := hK R hR (T.map (Function.Embedding.subtype _)) (by
    intro ρ hρ
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hρ
    exact ⟨x.2, hT x hx⟩)
  rwa [Finset.sum_map] at h

private lemma w133649 (w ρ s₀ : ℂ) (δ δ₀ M : ℝ) (hδ : 0 < δ) (hδ₀ : 0 < δ₀)
    (hw : ‖w‖ ≤ M) (h1 : δ ≤ ‖w - ρ‖) (h2 : δ₀ ≤ ‖s₀ - ρ‖) :
    ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖ ≤
      (M + ‖s₀‖) * ((1 + M) / δ + 1) * ((1 + ‖s₀‖) / δ₀ + 1) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans hw
  have ha : 0 < ‖w - ρ‖ := hδ.trans_le h1
  have hb : 0 < ‖s₀ - ρ‖ := hδ₀.trans_le h2
  have hne1 : w - ρ ≠ 0 := norm_pos_iff.mp ha
  have hne2 : s₀ - ρ ≠ 0 := norm_pos_iff.mp hb
  have heq : 1 / (w - ρ) - 1 / (s₀ - ρ) = (s₀ - w) / ((w - ρ) * (s₀ - ρ)) := by
    field_simp
    ring
  rw [heq, norm_div, norm_mul]
  have w401770 := norm_nonneg ρ
  have hs0 := norm_nonneg s₀
  have w653026 : ‖ρ‖ ≤ ‖w‖ + ‖w - ρ‖ := by
    have h := norm_sub_le w (w - ρ); rwa [sub_sub_cancel] at h
  have w337119 : ‖ρ‖ ≤ ‖s₀‖ + ‖s₀ - ρ‖ := by
    have h := norm_sub_le s₀ (s₀ - ρ); rwa [sub_sub_cancel] at h
  obtain ⟨A, w057948⟩ : ∃ A : ℝ, A = (1 + M) / δ + 1 := ⟨_, rfl⟩
  obtain ⟨B, w259668⟩ : ∃ B : ℝ, B = (1 + ‖s₀‖) / δ₀ + 1 := ⟨_, rfl⟩
  rw [← w057948, ← w259668]
  have w671926 : 0 < A := by rw [w057948]; positivity
  have hB0 : 0 < B := by rw [w259668]; positivity
  have hA : 1 + ‖ρ‖ ≤ A * ‖w - ρ‖ := by
    have h : 1 + M ≤ (1 + M) / δ * ‖w - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; nlinarith
    have he : A * ‖w - ρ‖ = (1 + M) / δ * ‖w - ρ‖ + ‖w - ρ‖ := by rw [w057948]; ring
    linarith
  have hB : 1 + ‖ρ‖ ≤ B * ‖s₀ - ρ‖ := by
    have h : 1 + ‖s₀‖ ≤ (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ₀]; nlinarith
    have he : B * ‖s₀ - ρ‖ = (1 + ‖s₀‖) / δ₀ * ‖s₀ - ρ‖ + ‖s₀ - ρ‖ := by rw [w259668]; ring
    linarith
  have w221939 : ‖s₀ - w‖ ≤ M + ‖s₀‖ := by have h := norm_sub_le s₀ w; linarith
  have hr1 : (1 : ℝ) ≤ 1 + ‖ρ‖ := by linarith
  have w367731 : (1 + ‖ρ‖) ^ 2 ≤ A * B * (‖w - ρ‖ * ‖s₀ - ρ‖) := by
    have h := mul_le_mul hA hB (by linarith) (by positivity)
    nlinarith
  have w462571 : ((1 + ‖ρ‖) ^ 2)⁻¹ ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    have h := Real.rpow_le_rpow_of_exponent_le hr1 (show (-(2 : ℝ)) ≤ -(7 / 4 : ℝ) by norm_num)
    rwa [Real.rpow_neg (by linarith), Real.rpow_two] at h
  calc ‖s₀ - w‖ / (‖w - ρ‖ * ‖s₀ - ρ‖) ≤ (M + ‖s₀‖) / (‖w - ρ‖ * ‖s₀ - ρ‖) := by gcongr
    _ ≤ (M + ‖s₀‖) * (A * B * ((1 + ‖ρ‖) ^ 2)⁻¹) := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity)]
        nlinarith
    _ = ((M + ‖s₀‖) * A * B) * ((1 + ‖ρ‖) ^ 2)⁻¹ := by ring
    _ ≤ ((M + ‖s₀‖) * A * B) * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left w462571 (by positivity)

private lemma w380354 (n ρ c w : ℂ) (hw : w - ρ ≠ 0) :
    HasDerivAt (fun v : ℂ => n * (1 / (v - ρ) - c)) (-(n / (w - ρ) ^ 2)) w := by
  have h1 : HasDerivAt (fun v : ℂ => (v - ρ)⁻¹) (-1 / (w - ρ) ^ 2) w :=
    ((hasDerivAt_id' w).sub_const ρ).inv hw
  have h2 := (h1.sub_const c).const_mul n
  convert h2 using 1
  · funext v; simp only [one_div]
  · ring

private lemma w157998 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F) (s₀ : ℂ)
    (hs₀ : F s₀ ≠ 0) (z₁ : ℂ) (hz₁ : F z₁ ≠ 0) :
    ∃ δ > 0, (∀ w ∈ ball z₁ δ, ∀ ρ : ℂ, F ρ = 0 → δ ≤ ‖w - ρ‖) ∧
      ∃ u : {ρ : ℂ // F ρ = 0} → ℝ, Summable u ∧
        ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ →
          ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))‖ ≤ u ρ := by
  obtain ⟨ε, hε, hsep⟩ := w034299 F hF.continuous z₁ hz₁
  obtain ⟨ε₀, hε₀, w817126⟩ := w034299 F hF.continuous s₀ hs₀
  have hdist : ∀ w ∈ ball z₁ (ε / 2), ∀ ρ : ℂ, F ρ = 0 → ε / 2 ≤ ‖w - ρ‖ := by
    intro w hw ρ hρ
    have h1 := hsep ρ hρ
    have h2 : ‖z₁ - w‖ < ε / 2 := by
      rw [mem_ball, dist_eq_norm] at hw; rwa [norm_sub_rev]
    have h3 : ‖z₁ - ρ‖ ≤ ‖z₁ - w‖ + ‖w - ρ‖ := norm_sub_le_norm_sub_add_norm_sub z₁ w ρ
    linarith
  refine ⟨ε / 2, by positivity, hdist, ?_⟩
  obtain ⟨M, w588167⟩ : ∃ M : ℝ, M = ‖z₁‖ + ε / 2 := ⟨_, rfl⟩
  obtain ⟨C, w742565⟩ : ∃ C : ℝ,
      C = (M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) * ((1 + ‖s₀‖) / ε₀ + 1) := ⟨_, rfl⟩
  refine ⟨fun ρ => C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))),
    (w506930 F hF hG s₀ hs₀).mul_left C, ?_⟩
  intro ρ w hw
  have w777156 : ‖w‖ ≤ M := by
    have h1 := norm_sub_norm_le w z₁
    have h2 : ‖w - z₁‖ < ε / 2 := by rw [mem_ball, dist_eq_norm] at hw; exact hw
    rw [w588167]; linarith
  have hb := w133649 w ρ s₀ (ε / 2) ε₀ M (by positivity) hε₀ w777156
    (hdist w hw ρ ρ.2) (w817126 ρ ρ.2)
  rw [norm_mul, Complex.norm_natCast]
  calc (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖1 / (w - ρ) - 1 / (s₀ - ρ)‖
      ≤ (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ((M + ‖s₀‖) * ((1 + M) / (ε / 2) + 1) *
          ((1 + ‖s₀‖) / ε₀ + 1) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = C * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * (1 + ‖(ρ : ℂ)‖) ^ (-(7 / 4 : ℝ))) := by
        rw [w742565]; ring

theorem w995429 (F : ℂ → ℂ) (hF : Differentiable ℂ F) (hG : w638497 F)
    (s s₀ : ℂ) (hs : F s ≠ 0) (hs₀ : F s₀ ≠ 0) :
    logDeriv F s - logDeriv F s₀ = w413046 F (fun ρ => 1 / (s - ρ) - 1 / (s₀ - ρ)) := by
  have hUo : IsOpen {z : ℂ | F z ≠ 0} := isOpen_ne_fun hF.continuous continuous_const
  have hUc : IsPreconnected {z : ℂ | F z ≠ 0} := by
    have h := (w778851 F hF s hs).isPathConnected_compl_of_one_lt_rank (by simp)
    have he : {ρ : ℂ | F ρ = 0}ᶜ = {z : ℂ | F z ≠ 0} := by ext z; simp
    rw [he] at h
    exact h.isConnected.isPreconnected
  have key : ∀ z₁ ∈ {z : ℂ | F z ≠ 0},
      DifferentiableAt ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ ∧
      deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁ = 0 := by
    intro z₁ hz₁
    obtain ⟨δ, hδ, hdist, u, hu, hle⟩ := w157998 F hF hG s₀ hs₀ z₁ hz₁
    have w713276 : ∀ (ρ : {ρ : ℂ // F ρ = 0}) (w : ℂ), w ∈ ball z₁ δ → w - (ρ : ℂ) ≠ 0 := by
      intro ρ w hw h
      have h1 := hdist w hw ρ ρ.2
      rw [h, norm_zero] at h1
      linarith
    have hdiff : ∀ ρ : {ρ : ℂ // F ρ = 0}, DifferentiableOn ℂ
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))
        (ball z₁ δ) := fun ρ w hw =>
      (w380354 _ _ _ w (w713276 ρ w hw)).differentiableAt.differentiableWithinAt
    have hz : z₁ ∈ ball z₁ δ := mem_ball_self hδ
    have hT := differentiableOn_tsum_of_summable_norm hu hdiff isOpen_ball hle
    have w416322 := hasSum_deriv_of_summable_norm hu hdiff isOpen_ball hle hz
    have w553500 := hT.differentiableAt (isOpen_ball.mem_nhds hz)
    have w364312 : DifferentiableAt ℂ (logDeriv F) z₁ := by
      have hA := (hF.analyticAt z₁).deriv
      exact hA.differentiableAt.div (hF z₁) hz₁
    refine ⟨w364312.sub w553500, ?_⟩
    rw [deriv_fun_sub w364312 w553500]
    have h1 : (fun ρ : {ρ : ℂ // F ρ = 0} => deriv
        (fun w => (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) z₁) =
        fun ρ : {ρ : ℂ // F ρ = 0} =>
          -((analyticOrderNatAt F (ρ : ℂ) : ℂ) / (z₁ - ρ) ^ 2) := by
      funext ρ
      exact (w380354 _ _ _ z₁ (w713276 ρ z₁ hz)).deriv
    rw [h1] at w416322
    rw [w416322.unique (w487642 F hF hG z₁ hz₁), sub_self]
  have w227239 : DifferentiableOn ℂ (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ))) {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).1.differentiableWithinAt
  have w197245 : Set.EqOn (deriv (fun w => logDeriv F w - ∑' ρ : {ρ : ℂ // F ρ = 0},
      (analyticOrderNatAt F (ρ : ℂ) : ℂ) * (1 / (w - ρ) - 1 / (s₀ - ρ)))) 0
      {z : ℂ | F z ≠ 0} :=
    fun z hz => (key z hz).2
  have hΦ := hUo.is_const_of_deriv_eq_zero hUc w227239 w197245 hs hs₀
  simp only [sub_self, mul_zero, tsum_zero, sub_zero] at hΦ
  simp only [w413046]
  linear_combination hΦ

end v642739
end Core
end v648205
