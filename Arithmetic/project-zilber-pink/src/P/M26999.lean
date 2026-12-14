import Mathlib
import P.M11339
import P.M54433

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Complex Metric

namespace w099071.A.w459004

theorem w168355 (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (F : Finset ℂ) (hF : ∀ z ∈ F, z ∈ U ∧ f z = 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U ∧ ∀ t, f t = (∏ z ∈ F, (t - z)) * g t := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨f, hf, fun t => by simp⟩
  | insert a F ha ih =>
    obtain ⟨g, hg, hfg⟩ := ih (fun z hz => hF z (Finset.mem_insert_of_mem hz))
    have haF := hF a (Finset.mem_insert_self a F)
    have hga : g a = 0 := by
      have h1 := hfg a
      rw [haF.2] at h1
      have hp : (∏ z ∈ F, (a - z)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro z hz h
        rw [sub_eq_zero] at h
        subst h
        exact ha hz
      exact (mul_eq_zero.mp h1.symm).resolve_left hp
    refine ⟨dslope g a, (Complex.differentiableOn_dslope (hU.mem_nhds haF.1)).mpr hg, fun t => ?_⟩
    have h2 := sub_smul_dslope g a t
    rw [hga, sub_zero, smul_eq_mul] at h2
    rw [hfg t, Finset.prod_insert ha, ← h2]
    ring

theorem w364915 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : v384309 μ κ * (16 * κ * 8 ^ (μ + 1)) = 1 := by
  unfold v384309
  exact one_div_mul_cancel (by positivity)

theorem w615567 (μ : ℕ) (κ : ℝ) (hκ : 1 ≤ κ) : 16 ≤ 16 * κ * 8 ^ (μ + 1) := by
  have w376869 : (1 : ℝ) ≤ 8 ^ (μ + 1) := one_le_pow₀ (by norm_num)
  nlinarith

end w099071.A.w459004

namespace w099071.A

open w099071.A.w459004

theorem w218208 (h0 : w835996) : w800264 := by
  intro μ κ ρ f ζ hρ w039027
  obtain ⟨hκ, hdiff, l, hl, w789970, w700477⟩ := w039027
  set θ := v384309 μ κ with w606571
  have hθ : 0 < θ := w341088 μ κ hκ
  have w212041 : θ * (16 * κ * 8 ^ (μ + 1)) = 1 := w364915 μ κ hκ
  have hX := w615567 μ κ hκ
  have w534937 : θ ≤ 1 / 16 := by nlinarith
  by_contra hcon
  have h1 : ((μ : ℕ∞) + 1) ≤ {z | z ∈ ball ζ (θ * ρ) ∧ f z = 0}.encard :=
    Order.add_one_le_of_lt (lt_of_not_ge hcon)
  obtain ⟨T, w894881, hTcard⟩ := Set.exists_subset_encard_eq h1
  have w493995 : T.encard = ((μ + 1 : ℕ) : ℕ∞) := by rw [hTcard]; push_cast; rfl
  obtain ⟨F, rfl⟩ := (Set.finite_of_encard_eq_coe w493995).exists_finset_coe
  have w165002 : F.card = μ + 1 := by
    rw [Set.encard_coe_eq_coe_finsetCard] at w493995
    exact_mod_cast w493995
  have w191572 : ∀ z ∈ F, ‖z - ζ‖ < θ * ρ ∧ f z = 0 := fun z hz => by
    have h := w894881 (Finset.mem_coe.mpr hz)
    exact ⟨by simpa [mem_ball, dist_eq_norm] using h.1, h.2⟩
  obtain ⟨g, hg, hfg⟩ := w168355 f (ball ζ (2 * ρ)) isOpen_ball hdiff F (fun z hz =>
    ⟨by rw [mem_ball, dist_eq_norm]; nlinarith [(w191572 z hz).1], (w191572 z hz).2⟩)
  set M := κ * ‖w046811 l f ζ‖ * ρ ^ l with hM
  have w337119 : 0 < (ρ / 2) ^ (μ + 1) := by positivity
  have w825584 : ∀ t ∈ sphere ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    rw [mem_sphere, dist_eq_norm] at ht
    have w728137 : (ρ / 2) ^ (μ + 1) ≤ ‖∏ z ∈ F, (t - z)‖ := by
      rw [norm_prod, ← w165002, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro z hz
      have hz' := (w191572 z hz).1
      have h3 := norm_sub_norm_le (t - ζ) (z - ζ)
      rw [sub_sub_sub_cancel_right] at h3
      nlinarith
    have hft : ‖f t‖ ≤ M := w700477 t (by rw [mem_closedBall, dist_eq_norm]; exact ht.le)
    rw [hfg t, norm_mul] at hft
    rw [le_div_iff₀ w337119]
    nlinarith [norm_nonneg (g t)]
  have w660186 : ∀ t ∈ closedBall ζ ρ, ‖g t‖ ≤ M / (ρ / 2) ^ (μ + 1) := by
    intro t ht
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      (hg.diffContOnCl_ball (closedBall_subset_ball (by linarith : ρ < 2 * ρ))) ?_ ?_
    · rw [frontier_ball _ hρ.ne']
      exact w825584
    · rw [closure_ball _ hρ.ne']
      exact ht
  have w740289 : ∀ t ∈ closedBall ζ (θ * ρ), ‖f t‖ ≤ (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm] at ht
    have w728137 : ‖∏ z ∈ F, (t - z)‖ ≤ (2 * θ * ρ) ^ (μ + 1) := by
      rw [norm_prod, ← w165002, ← Finset.prod_const]
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro z hz
      have hz' := (w191572 z hz).1
      have h3 := norm_sub_le_norm_sub_add_norm_sub t ζ z
      rw [norm_sub_rev ζ z] at h3
      linarith
    rw [hfg t, norm_mul]
    exact mul_le_mul w728137 (w660186 t (by rw [mem_closedBall, dist_eq_norm]; nlinarith))
      (norm_nonneg _) (by positivity)
  have w002545 : 0 < θ * ρ := mul_pos hθ hρ
  have key := h0 f ζ (θ * ρ) _ w002545
    (hdiff.diffContOnCl_ball (closedBall_subset_ball (by nlinarith))) w740289 l
  have he : (2 * θ * ρ) ^ (μ + 1) * (M / (ρ / 2) ^ (μ + 1)) =
      (4 * θ) ^ (μ + 1) * κ * (‖w046811 l f ζ‖ * ρ ^ l) := by
    rw [hM, mul_div_assoc', ← div_mul_eq_mul_div, ← div_pow]
    have : 2 * θ * ρ / (ρ / 2) = 4 * θ := by field_simp; ring
    rw [this]
    ring
  rw [he, mul_pow] at key
  have hA : 0 < ‖w046811 l f ζ‖ * ρ ^ l := mul_pos (norm_pos_iff.mpr w789970) (by positivity)
  have w362322 : θ ^ l ≤ (4 * θ) ^ (μ + 1) * κ := by
    have : θ ^ l * (‖w046811 l f ζ‖ * ρ ^ l) ≤ ((4 * θ) ^ (μ + 1) * κ) * (‖w046811 l f ζ‖ * ρ ^ l) := by
      nlinarith
    exact le_of_mul_le_mul_right this hA
  have w462571 : θ ^ (μ + 1) ≤ θ ^ (l + 1) :=
    pow_le_pow_of_le_one hθ.le (by linarith) (by omega)
  have w310665 : (4 : ℝ) ^ (μ + 1) ≤ 8 ^ (μ + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have w567970 : 0 < θ ^ l := pow_pos hθ l
  have w058641 : θ ^ l ≤ (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by
    rw [mul_pow] at w362322
    have w336326 : 0 ≤ κ := by linarith
    calc θ ^ l ≤ 4 ^ (μ + 1) * θ ^ (μ + 1) * κ := w362322
      _ ≤ 8 ^ (μ + 1) * θ ^ (l + 1) * κ := by gcongr
      _ = (8 : ℝ) ^ (μ + 1) * κ * θ * θ ^ l := by ring
  have w306891 : (8 : ℝ) ^ (μ + 1) * κ * θ = 1 / 16 := by linear_combination w212041 / 16
  rw [w306891] at w058641
  linarith

theorem w079355 : w800264 := w218208 w010748

end w099071.A
