import P.M40020

noncomputable section

open Metric Set Filter Topology Asymptotics

namespace w439130.w705092.Order

private lemma w501133 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E]
    {g : ℂ → E} {t : ℂ} {r B : ℝ} (hr : 0 < r) (hg : DifferentiableOn ℂ g (ball t (4 * r)))
    (hB : ∀ w ∈ ball t (4 * r), ‖g w‖ ≤ B) :
    ‖deriv g t‖ ≤ B / r ∧
      ∀ h : ℂ, ‖h‖ < r → ‖g (t + h) - g t - h • deriv g t‖ ≤ B / r ^ 2 * ‖h‖ ^ 2 := by
  have hsub : ∀ z ∈ ball t (2 * r), closedBall z r ⊆ ball t (4 * r) := by
    intro z hz w hw
    rw [mem_ball] at hz ⊢
    rw [mem_closedBall] at hw
    linarith [dist_triangle w z t]
  have w110546 : ∀ z ∈ ball t (2 * r), ‖deriv g z‖ ≤ B / r := by
    intro z hz
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hg.diffContOnCl_ball (hsub z hz))
      fun w hw => hB w (hsub z hz (sphere_subset_closedBall hw))
  have hg' : DifferentiableOn ℂ (deriv g) (ball t (4 * r)) := hg.deriv isOpen_ball
  have w469865 : ∀ z ∈ ball t r, ‖deriv (deriv g) z‖ ≤ B / r / r := by
    intro z hz
    have hz' : z ∈ ball t (2 * r) := ball_subset_ball (by linarith) hz
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (hg'.diffContOnCl_ball (hsub z hz'))
      fun w hw => w110546 w ?_
    rw [mem_sphere] at hw
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle w z t]
  have hdiff : ∀ z ∈ ball t (4 * r), DifferentiableAt ℂ g z :=
    fun z hz => hg.differentiableAt (isOpen_ball.mem_nhds hz)
  have w380158 : ∀ z ∈ ball t (4 * r), DifferentiableAt ℂ (deriv g) z :=
    fun z hz => hg'.differentiableAt (isOpen_ball.mem_nhds hz)
  have h4 : ball t r ⊆ ball t (4 * r) := ball_subset_ball (by linarith)
  have hlip : ∀ z ∈ ball t r, ‖deriv g z - deriv g t‖ ≤ B / r / r * ‖z - t‖ := fun z hz =>
    (convex_ball t r).norm_image_sub_le_of_norm_deriv_le (fun w hw => w380158 w (h4 hw)) w469865
      (mem_ball_self hr) hz
  refine ⟨w110546 t (mem_ball_self (by linarith)), fun h hh => ?_⟩
  have hs : closedBall t ‖h‖ ⊆ ball t r := closedBall_subset_ball hh
  have w197245 : ∀ z ∈ closedBall t ‖h‖, HasDerivWithinAt (fun w => g w - (w - t) • deriv g t)
      (deriv g z - deriv g t) (closedBall t ‖h‖) z := by
    intro z hz
    have := ((hdiff z (h4 (hs hz))).hasDerivAt).sub
      (((hasDerivAt_id z).sub_const t).smul_const (deriv g t))
    have h' : HasDerivWithinAt (g - fun y => (y - t) • deriv g t) (deriv g z - deriv g t)
        (closedBall t ‖h‖) z := by simpa using this.hasDerivWithinAt
    exact h'
  have w700477 : ∀ z ∈ closedBall t ‖h‖, ‖deriv g z - deriv g t‖ ≤ B / r / r * ‖h‖ := by
    intro z hz
    refine (hlip z (hs hz)).trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · rw [← dist_eq_norm]; exact hz
    · exact (norm_nonneg _).trans (w469865 t (mem_ball_self hr))
  have hmem : t + h ∈ closedBall t ‖h‖ := by simp [dist_eq_norm]
  have := (convex_closedBall t ‖h‖).norm_image_sub_le_of_norm_hasDerivWithin_le w197245 w700477
    (mem_closedBall_self (norm_nonneg h)) hmem
  simp only [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at this
  calc ‖g (t + h) - g t - h • deriv g t‖ = ‖g (t + h) - h • deriv g t - g t‖ := by
        rw [sub_right_comm]
    _ ≤ B / r / r * ‖h‖ * ‖h‖ := this
    _ = B / r ^ 2 * ‖h‖ ^ 2 := by ring

theorem w120976 : w488330 := by
  classical
  intro ι O f hf
  obtain ⟨hO, hd, hb⟩ := hf
  have h2 : 0 < (2 : ENNReal).toReal := by norm_num
  have mem : ∀ t ∈ O, Memℓp (fun i => f i t) 2 := by
    intro t ht
    obtain ⟨M, hM⟩ := hb t ht
    refine memℓp_gen' (C := M) fun s => ?_
    have := hM.self_of_nhds s
    simpa [Real.rpow_two] using this
  let Φ : ℂ → lp (fun _ : ι => ℂ) 2 := fun t =>
    if h : Memℓp (fun i => f i t) 2 then ⟨fun i => f i t, h⟩ else 0
  have hΦ : ∀ t ∈ O, ∀ i, Φ t i = f i t := by
    intro t ht i
    simp only [Φ, mem t ht, ↓reduceDIte]
  refine ⟨Φ, ?_, fun t ht => ⟨hΦ t ht, ?_⟩⟩
  swap
  · have := lp.norm_rpow_eq_tsum h2 (Φ t)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    rw [this, w603343]
    exact tsum_congr fun i => by rw [hΦ t ht i]
  intro t ht
  obtain ⟨M, hM⟩ := hb t ht
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hM.and (hO.mem_nhds ht))
  set r := ρ / 4 with w125413
  have hr : 0 < r := by positivity
  have hρr : 4 * r = ρ := by rw [w125413]; ring
  let F : Finset ι → ℂ → lp (fun _ : ι => ℂ) 2 := fun A w => ∑ i ∈ A, lp.single 2 i (f i w)
  have w995398 : ∀ A, ∀ w ∈ O, HasDerivAt (F A) (∑ i ∈ A, lp.single 2 i (deriv (f i) w)) w := by
    intro A w hw
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hfi := ((hd i).differentiableAt (hO.mem_nhds hw)).hasDerivAt
    exact (lp.singleContinuousLinearMap ℂ (fun _ : ι => ℂ) 2 i).hasFDerivAt.comp_hasDerivAt w hfi
  have w142556 : ∀ A, DifferentiableOn ℂ (F A) (ball t (4 * r)) := fun A w hw =>
    (w995398 A w (hball w (hρr ▸ hw)).2).differentiableAt.differentiableWithinAt
  have w172889 : ∀ A, ∀ w ∈ ball t (4 * r), ‖F A w‖ ≤ √M := by
    intro A w hw
    refine Real.le_sqrt_of_sq_le ?_
    have := lp.norm_sum_single h2 (fun i => f i w) A
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this
    show ‖∑ i ∈ A, lp.single 2 i (f i w)‖ ^ 2 ≤ M
    rw [this]
    exact (hball w (hρr ▸ hw)).1 A
  have hT := fun A => w501133 hr (w142556 A) (w172889 A)
  have w971667 : Memℓp (fun i => deriv (f i) t) 2 := by
    refine memℓp_gen' (C := (√M / r) ^ 2) fun s => ?_
    have := lp.norm_sum_single h2 (fun i => deriv (f i) t) s
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at this ⊢
    rw [← this, ← (w995398 s t ht).deriv]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT s).1 2
  let D : lp (fun _ : ι => ℂ) 2 := ⟨fun i => deriv (f i) t, w971667⟩
  refine (HasDerivAt.differentiableAt (f' := D) ?_).differentiableWithinAt
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_id one_lt_two)
  refine IsBigO.of_bound (√M / r ^ 2) ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with h hh
  rw [mem_ball_zero_iff] at hh
  have w125360 : t + h ∈ O := (hball (t + h) (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)).2
  rw [norm_pow]
  refine lp.norm_le_of_forall_sum_le h2 (by positivity) fun s => ?_
  have key := (hT s).2 h hh
  rw [(w995398 s t ht).deriv] at key
  have hsum : F s (t + h) - F s t - h • ∑ i ∈ s, lp.single 2 i (deriv (f i) t) =
      ∑ i ∈ s, lp.single 2 i (f i (t + h) - f i t - h • deriv (f i) t) := by
    simp only [F, Finset.smul_sum, ← lp.single_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    simp [lp.single_apply, Pi.single_apply]
  rw [hsum] at key
  have hn := lp.norm_sum_single h2 (fun i => f i (t + h) - f i t - h • deriv (f i) t) s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn ⊢
  have w721131 : ∀ i, (Φ (t + h) - Φ t - h • D) i = f i (t + h) - f i t - h • deriv (f i) t := by
    intro i
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, hΦ _ w125360, hΦ t ht]
    rfl
  simp only [w721131, ← hn]
  exact pow_le_pow_left₀ (norm_nonneg _) key 2

end w439130.w705092.Order
