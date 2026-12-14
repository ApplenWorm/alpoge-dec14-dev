import Mathlib

set_option autoImplicit false

open Filter Topology UniformSpace
open scoped InnerProductSpace

namespace w675311.w776185.w493630
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]

theorem w775305 (d : Module.End ℂ S) (σ : S →L[ℂ] S) (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) {a w : Completion S} {s s' : ℕ → S}
    (h1 : Tendsto (fun j => ((d (s j) : S) : Completion S)) atTop (𝓝 a)) (h2 : Tendsto (fun j => (s' j : Completion S)) atTop (𝓝 w))
    (h3 : Tendsto (fun j => ((d (s' j) : S) : Completion S)) atTop (𝓝 0)) : ⟪a, σ.completion w⟫_ℂ = 0 := by
  have k : ∀ u, ⟪((d u : S) : Completion S), σ.completion w⟫_ℂ = 0 := fun u => by
    have a1 := (tendsto_const_nhds (x := ((d u : S) : Completion S))).inner (𝕜 := ℂ) ((σ.completion.continuous.tendsto w).comp h2)
    have a2 := ((tendsto_const_nhds (x := (u : Completion S))).inner (𝕜 := ℂ) ((σ.completion.continuous.tendsto 0).comp h3)).neg
    rw [map_zero, inner_zero_right, neg_zero] at a2
    refine tendsto_nhds_unique a1 (a2.congr fun j => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, st]
  exact tendsto_nhds_unique (h1.inner (𝕜 := ℂ) (tendsto_const_nhds (x := σ.completion w))) (tendsto_const_nhds.congr fun j => (k _).symm)

theorem w301269 (X Y : S →L[ℂ] S) (v : Completion S) : ‖X.completion v - Y.completion v‖ ≤ ‖Y - X‖ * ‖v‖ := by
  induction v using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih a =>
    rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe,
      norm_sub_rev]
    exact (Y - X).le_opNorm a

theorem v046139 {B : Type} [TopologicalSpace B] (O : Set B) (σ : S →L[ℂ] S) (τ : B → S →L[ℂ] S) (k : B → Completion S) (b : Completion S) (hτ : ContinuousOn τ O)
    (co : ∀ s ∈ O, ∃ C, 0 ≤ C ∧ ∀ u : S, ‖u‖ ^ 2 ≤ C * ‖⟪u, σ (τ s u)⟫_ℂ‖)
    (or : ∀ s ∈ O, ∀ t ∈ O, ⟪k t - b, σ.completion ((τ s).completion (k s))⟫_ℂ = 0) : ContinuousOn k O := fun s hs => by
  obtain ⟨C, C0, hC⟩ := co s hs
  have hC' : ∀ u : Completion S, ‖u‖ ^ 2 ≤ C * ‖⟪u, σ.completion ((τ s).completion u)⟫_ℂ‖ := fun u => by
    induction u using Completion.induction_on with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a => simpa only [ContinuousLinearMap.completion_apply_coe, Completion.inner_coe, Completion.norm_coe] using hC a
  have e : Tendsto (fun t => C * ‖σ.completion‖ * ‖τ t - τ s‖) (𝓝[O] s) (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (hτ s hs)).const_mul (C * ‖σ.completion‖)
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using e.mul_const (2 * ‖k s‖)) (g := fun t => C * ‖σ.completion‖ * ‖τ t - τ s‖ * (2 * ‖k s‖)))
  filter_upwards [self_mem_nhdsWithin, e.eventually (gt_mem_nhds one_half_pos)] with t ht h
  have z : ∀ r ∈ O, ⟪k t - k s, σ.completion ((τ r).completion (k r))⟫_ℂ = 0 := fun r hr => by
    rw [← sub_sub_sub_cancel_right _ _ b, inner_sub_left, or r hr t ht, or r hr s hs, sub_zero]
  have h1 := hC' (k t - k s)
  rw [map_sub (τ s).completion, map_sub, inner_sub_right, z s hs, ← z t ht, ← inner_sub_right, ← map_sub] at h1
  have h2 := (norm_inner_le_norm (𝕜 := ℂ) (k t - k s) _).trans (mul_le_mul_of_nonneg_left ((σ.completion.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ((w301269 (τ s) (τ t) (k t)).trans (mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (k t) (k s)) (norm_nonneg _))) (norm_nonneg _)))
    (norm_nonneg _))
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 C0)
  have h4 : 0 ≤ C * ‖σ.completion‖ * ‖τ t - τ s‖ := by positivity
  rcases (norm_nonneg (k t - k s)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have h5 : ‖k t - k s‖ ≤ C * ‖σ.completion‖ * ‖τ t - τ s‖ * (‖k t - k s‖ + ‖k s‖) := le_of_mul_le_mul_left (by linarith) h0
    nlinarith

theorem w201113 {S' : Type} [NormedAddCommGroup S'] [InnerProductSpace ℂ S'] (σ : S →L[ℂ] S) (σ' : S' →L[ℂ] S') (e : S' →L[ℂ] S) (e' : S →L[ℂ] S')
    (r : ∀ u, e (e' u) = u) (q : ∀ u v, ⟪e u, σ (e v)⟫_ℂ = ⟪u, σ' v⟫_ℂ) (sq : σ' * σ' = 1) (u : S) : ‖u‖ ^ 2 ≤ ‖e‖ ^ 2 * ‖⟪u, σ (e (σ' (e' u)))⟫_ℂ‖ := by
  have h := q (e' u) (σ' (e' u))
  have h' := e.le_opNorm (e' u)
  rw [r] at h h'
  rw [h, show σ' (σ' (e' u)) = e' u from congrArg (· (e' u)) sq, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h' 2

end w675311.w776185.w493630
