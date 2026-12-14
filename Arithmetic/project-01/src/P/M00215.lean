import P.M61363

open scoped InnerProductSpace

namespace w439130.w772194.w688581

theorem w242539 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : Submodule ℂ E) (x : E) (c : ℝ) (hc : 0 ≤ c) (h : ∀ w ∈ V, ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2) :
    ‖x - (Vᗮ.starProjection x)‖ ^ 2 ≤ c := by
  set u := x - Vᗮ.starProjection x with w428303
  have hu : u ∈ Vᗮᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have w682047 : u ∈ V.topologicalClosure := by
    rwa [Submodule.orthogonal_orthogonal_eq_closure] at hu
  have w181343 : IsClosed {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have w108786 : ‖⟪u, x⟫_ℂ‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
    have hsub : (V : Set E) ⊆ {w : E | ‖⟪w, x⟫_ℂ‖ ^ 2 ≤ c * ‖w‖ ^ 2} := fun w hw => h w hw
    have := closure_minimal hsub w181343
    exact this (by rw [← Submodule.topologicalClosure_coe]; exact w682047)
  have w576170 : ⟪u, Vᗮ.starProjection x⟫_ℂ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (Submodule.starProjection_apply_mem Vᗮ x) hu
  have w960908 : ⟪u, x⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have : ⟪u, u⟫_ℂ = ⟪u, x⟫_ℂ - ⟪u, Vᗮ.starProjection x⟫_ℂ := by
      rw [w428303, inner_sub_right]
    rw [w576170, sub_zero] at this
    rw [← this, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  rw [w960908, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at w108786
  rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
  · rw [← h0]; simpa using hc
  · have h2 : 0 < ‖u‖ ^ 2 := by positivity
    nlinarith
end w439130.w772194.w688581
