import P.M47911

set_option autoImplicit false
noncomputable section
namespace w581521.N.w212605
open Matrix Complex Filter Topology w581521.w063846 Metric

theorem w236842 : w912355 := fun _ a => a.w236842.imp fun _ h _ ⟨t, ht, x, hx, e⟩ => ⟨t, ht, x, hx, e, h t ht x hx _ e⟩

theorem w467459 : w268837 := fun D M κ _ θ 𝒯 _ _ B a x₀ h => by
  obtain ⟨Θ, w464246, -, w009972, h0, e⟩ := B.ext a
  obtain ⟨u, v, hu, w573381, w592866, w743629, s⟩ := generalized_tube_lemma (isCompact_closedBall (0 : Fin a.m → ℂ) 1)
    (isCompact_singleton (x := D.co D.y₀ x₀)) (isOpen_analyticAt ℂ Θ) fun p m => w464246 p ⟨m.1, x₀, h, m.2.symm⟩
  obtain ⟨δ, d0, d⟩ := (isCompact_closedBall (0 : Fin a.m → ℂ) 1).exists_thickening_subset_open hu w592866
  rw [thickening_closedBall d0 zero_le_one] at d
  obtain ⟨δ', w761428, d'⟩ := Metric.isOpen_iff.1 w573381 _ (w743629 rfl)
  have c : ∀ᶠ η : ℝ in 𝓝 0, Real.exp (Real.pi * η / M) < δ + 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using d0)
  obtain ⟨η, ⟨c1, c2, w915672⟩, w512593⟩ := (((c.and ((gt_mem_nhds w761428).and (gt_mem_nhds h0))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨η, w512593, Θ, fun p m => s ⟨d (ball_subset_ball c1.le m.1), d' (ball_subset_ball c2.le m.2)⟩,
    (e x₀ h).mono fun x k z y hz => k z y fun j => (neg_lt_neg w915672).trans (hz j)⟩

end w581521.N.w212605
