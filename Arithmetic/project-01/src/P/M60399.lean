import P.M63090
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace w341306.w776185
namespace w260135
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : w303889 S)

theorem v252668 (u : S) : h.H (h.H u) = h.H u := by
  have e : h.H * (h.H + (h.D * h.D' + h.D' * h.D) * h.G) = h.H * 1 := by rw [h.split]
  rw [mul_add, ← mul_assoc, mul_add, ← mul_assoc, ← mul_assoc, h.HD, h.w563453, zero_mul, zero_mul, add_zero, zero_mul, add_zero, mul_one] at e
  exact LinearMap.congr_fun e u

theorem le (u : S) : ‖h.H u‖ ≤ ‖u‖ := by
  have a := norm_inner_le_norm (𝕜 := ℂ) u (h.H (h.H u))
  rw [← h.w740367, ← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, v252668] at a
  rcases (norm_nonneg (h.H u)).eq_or_lt with z | z
  · rw [← z]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right a z
end w260135

theorem w517234 : v754175 → w252727 := by
  intro w302158 S _ _ h h₁ P P' x x' A A' δ N
  have := h₁.fin
  refine ⟨?_, fun u u1 u0 => ?_⟩
  · have ex : ∀ β, ∃ w ∈ (LinearMap.range h₁.H : Set S), w499469 h h₁ A (h.H β) w := fun β =>
      cauchySeq_tendsto_of_isComplete (LinearMap.range h₁.H).complete_of_finiteDimensional (fun n => ⟨_, rfl⟩)
        (cauchySeq_of_le_geometric δ ‖h.H β‖ (by linarith [N.small]) fun n => by
          have b := ((w302158 S h h₁ P P' x x' A A' δ N _ (w260135.v252668 h β)).1 n).2.2.2
          rw [dist_comm, dist_eq_norm, ← map_sub, Finset.sum_range_succ, add_sub_cancel_left, mul_comm]
          refine (w260135.le h₁ _).trans (le_trans ?_ b)
          rw [w687516, add_assoc]
          exact le_add_of_nonneg_right (by positivity))
    choose w w247127 w187560 using ex
    refine ⟨linearMapOfTendsto (l := atTop) w (fun n => h₁.H ∘ₗ (∑ k ∈ Finset.range n, h.term A k) ∘ₗ h.H) (tendsto_pi_nhds.2 fun β => ?_), fun β hβ => ⟨?_, ?_⟩⟩
    · simp only [LinearMap.comp_apply, LinearMap.sum_apply]
      exact w187560 β
    · have := w187560 β
      rwa [hβ] at this
    · obtain ⟨v, w573381⟩ := w247127 β
      show h₁.H (w β) = w β
      rw [← w573381, w260135.v252668]
  have d : h.D u + A u = 0 := by
    have := LinearMap.congr_fun h₁.w286322 u
    rwa [Module.End.mul_apply, u1, N.w445809] at this
  have d' : h.D' u + A' u = 0 := by
    have := LinearMap.congr_fun h₁.w742467 u
    rwa [Module.End.mul_apply, u1, N.w071924] at this
  have g := h.w938749 u
  have b := N.bound u
  have b' := N.bound' u
  rw [u0, sub_zero] at g
  rw [eq_neg_of_add_eq_zero_right d, norm_neg] at b
  rw [eq_neg_of_add_eq_zero_right d', norm_neg] at b'
  have p : 0 ≤ w687516 h.D h.D' u := by rw [w687516]; positivity
  have q := mul_le_mul_of_nonneg_right N.small p
  rw [w687516] at *
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg (h.D u), norm_nonneg (h.D' u)])
end w341306.w776185
