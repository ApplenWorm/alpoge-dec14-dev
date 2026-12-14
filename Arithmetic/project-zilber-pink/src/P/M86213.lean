import P.M06671

set_option autoImplicit false
noncomputable section
namespace w581521.w399875.w497977
open Matrix Complex w581521.w063846 w581521.H Filter Topology Metric
open MvPolynomial (eval)
open w810138.w527224 (w488775 w175802 w615345 w095070 w628036 w953472 v074912 w965520 w617739 v968609 w046834 w619806 w385141 w645110 w056380)
open w810138.w468798 (v017302)
open w581521.v783488 (w207321 w052118 v996760 w925139 w468274 w177209 w467740 w541248)
open Function.Periodic
variable {D : w063846}

theorem w069986 {m : ℝ} (hm : 0 < m) {q : ℂ} (h : q ∈ ball (0 : ℂ) 1) (h0 : q ≠ 0) : ∃ u ∈ v017302, qParam m u = q :=
  ⟨_, (norm_qParam_lt_iff hm 0 _).1 (by rw [qParam_right_inv hm.ne' h0]; simpa using h), qParam_right_inv hm.ne' h0⟩

theorem w013419 {m C : ℝ} (hm : 0 < m) {f : ℂ → ℂ} (d : ∀ u ∈ v017302, DifferentiableAt ℂ f u) (p : ∀ u ∈ v017302, f (u + m) = f u)
    (b : ∀ u ∈ v017302, ‖f u‖ ≤ C) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ ∀ u ∈ v017302, F (qParam m u) = f u := by
  have w855738 : Function.Periodic (v017302.indicator f) m := fun u => by
    have e : u + m ∈ v017302 ↔ u ∈ v017302 := by simp [v017302]
    by_cases h : u ∈ v017302
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (e.2 h), p u h]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt e.1 h)]
  have d' : ∀ u ∈ v017302, DifferentiableAt ℂ (v017302.indicator f) u := fun u h => (d u h).congr_of_eventuallyEq
    (((isOpen_lt continuous_const continuous_im).eventually_mem h).mono fun _ h => Set.indicator_of_mem h f)
  have ev : ∀ᶠ z in comap im atTop, z ∈ v017302 := preimage_mem_comap (Ioi_mem_atTop 0)
  refine ⟨cuspFunction m (v017302.indicator f), fun q h => DifferentiableAt.differentiableWithinAt ?_,
    fun u h => (eq_cuspFunction hm.ne' w855738 u).trans (Set.indicator_of_mem h f)⟩
  by_cases h0 : q = 0
  · exact h0 ▸ differentiableAt_cuspFunction_zero hm w855738 (ev.mono d') (Asymptotics.IsBigO.of_bound C (ev.mono fun z h => by
      rw [Set.indicator_of_mem h, Pi.one_apply, norm_one, mul_one]; exact b z h))
  · obtain ⟨u, hu, rfl⟩ := w069986 hm h h0
    exact differentiableAt_cuspFunction hm.ne' w855738 (d' u hu)

theorem v348889 {N : ℕ} {Ω : Set (Fin N → ℂ)} (o : IsOpen Ω) (c : Convex ℝ Ω) {F : ℂ → Fin N → ℂ}
    (d : DifferentiableOn ℂ F (ball 0 1)) (m : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → F q ∈ Ω) : F 0 ∈ Ω := by
  by_contra n
  obtain ⟨l, hl⟩ := RCLike.geometric_hahn_banach_open_point (𝕜 := ℂ) c o n
  have b : ∀ᶠ q in 𝓝 (0 : ℂ), q ∈ ball (0 : ℂ) 1 := ball_mem_nhds _ one_pos
  have k : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → ‖cexp (l (F q))‖ < ‖cexp (l (F 0))‖ := fun q h h0 => by
    rw [norm_exp, norm_exp]; exact Real.exp_lt_exp.2 (hl _ (m q h h0))
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := ((((norm_eventually_eq_of_isLocalMax (f := fun q => cexp (l (F q))) (b.mono fun q h =>
    (l.differentiableAt.comp q (d.differentiableAt (isOpen_ball.mem_nhds h))).cexp) (b.mono fun q h => by
      by_cases h0 : q = 0
      exacts [h0 ▸ le_rfl, (k q h h0).le])).and b).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := {0}ᶜ))).exists
  exact (k q h2 h3).ne h1

theorem w443008 {m : ℝ} (hm : 0 < m) {β : ℂ → w295602 D.n ℝ} (mp : Set.MapsTo β v017302 D.X)
    (w464246 : AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) v017302) (p : ∀ u ∈ v017302, β (u + m) = β u) :
    ∃ β' : ℂ → w295602 D.n ℝ, Set.MapsTo β' (ball 0 1) D.X ∧ AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β' u)) (ball 0 1) ∧
      ContinuousAt β' 0 ∧ ∀ u ∈ v017302, β' (qParam m u) = β u := by
  obtain ⟨c⟩ := w589918 D
  obtain ⟨G, -, hG⟩ := v783488.w309628.left c
  obtain ⟨C, hC⟩ := c.op.2.2.1.exists_norm_le
  choose F d hF using fun i => w013419 (f := fun u => G (D.co D.y₀ (β u)) i) (C := C) hm (fun u h =>
    differentiableAt_pi.1 ((v783488.w690583.v957874 G _).comp (w464246 u h)).differentiableAt i) (fun u h => by rw [p u h]) fun u h => by
      rw [hG _ (mp h)]; exact (norm_le_pi_norm _ i).trans (hC _ (c.bij.2 _ (mp h)).1)
  have e : ∀ u ∈ v017302, (fun i => F i (qParam m u)) = c.cd (β u) := fun u h => (funext fun i => hF i u h).trans (hG _ (mp h))
  have d' : DifferentiableOn ℂ (fun q i => F i q) (ball 0 1) := differentiableOn_pi.2 d
  have m1 : ∀ q ∈ ball (0 : ℂ) 1, q ≠ 0 → (fun i => F i q) ∈ c.Ω := fun q h h0 => by
    obtain ⟨u, hu, rfl⟩ := w069986 hm h h0
    exact e u hu ▸ (c.bij.2 _ (mp hu)).1
  have w066881 : ∀ q ∈ ball (0 : ℂ) 1, (fun i => F i q) ∈ c.Ω := fun q h => by
    by_cases h0 : q = 0
    exacts [h0 ▸ v348889 c.op.1 c.op.2.1 d' m1, m1 q h h0]
  have a := d'.analyticOnNhd isOpen_ball
  exact ⟨fun q => c.pt fun i => F i q, fun q h => (c.bij.1 _ (w066881 q h)).1, AnalyticOnNhd.congr isOpen_ball
    (fun q h => (v783488.w690583.v957874 c.B.mulVecLin _).comp (a q h)) fun q h => (v783488.w309628.w929001 c (w066881 q h)).symm,
    ContinuousAt.comp (f := fun q i => F i q) (c.w464246.1 _ (w066881 0 (mem_ball_self one_pos))).continuousAt
      (a 0 (mem_ball_self one_pos)).continuousAt, fun u h => by beta_reduce; rw [e u h, (c.bij.2 _ (mp h)).2.1]⟩

theorem w717340 (n : ℕ) (B : ℝ) : {A : w427199 n ℤ | w488775 B A}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => (isCompact_closedBall (0 : ℤ) B).finite_of_discrete).subset
    fun _ h i j => mem_closedBall_zero_iff.2 (h i j)

theorem w905648 : w358812 := fun _ _ us eq un D => by
  obtain ⟨c, hc⟩ := us D
  obtain ⟨c', he⟩ := eq D
  refine ⟨6 * c, fun m β T mp w464246 m0 w748634 p => ?_⟩
  have ha : ∀ (Y δ κ : ℝ) t, 0 < δ → ‖t - Y * I‖ ≤ Y - δ → Y ≤ κ * δ → Eqv D (κ ^ c) (β (Y * I)) (β t) := fun Y δ κ t h1 h2 h3 => by
    have s : ball (Y * I) Y ⊆ v017302 := fun u h => by
      have := (abs_lt.1 ((abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 h))).1
      simpa [v017302] using this
    have b : t ∈ ball (Y * I) Y := mem_ball_iff_norm.2 (by linarith)
    have w279962 := pos_of_mem_ball b
    exact w318824 (mp (s (mem_ball_self w279962))) (mp (s b)) (pow_le_pow_left₀ (div_nonneg w279962.le (by linarith))
      ((div_le_div_of_nonneg_left w279962.le h1 (by linarith)).trans ((div_le_iff₀ h1).2 h3)) c) (hc β _ Y (mp.mono_left s) (w464246.mono s) t b)
  have E : ∀ x : ℕ, Eqv D ((x + 2) ^ (6 * c)) (β I) (β (I + x)) := fun x => by
    have x0 : (0 : ℝ) ≤ x := x.cast_nonneg
    have k : ∀ z : ℝ, z ^ 2 ≤ x ^ 2 → Eqv D (((x + 2) ^ 3) ^ c) (β ((x ^ 2 + 1 : ℝ) * I)) (β (I + z)) := fun z h =>
      ha _ (1 / 2) _ _ one_half_pos ((abs_le_of_sq_le_sq' (by
        rw [Complex.sq_norm, normSq_apply]
        simp only [sub_re, add_re, I_re, ofReal_re, mul_re, ofReal_im, I_im, sub_im, add_im, mul_im]
        nlinarith) (by nlinarith)).2) (by nlinarith [pow_nonneg x0 3])
    have := w149456 (by positivity) (by positivity) (w203570 (k 0 (by simp))) (k x le_rfl)
    rwa [ofReal_zero, add_zero, ofReal_natCast, ← mul_pow, ← pow_add, ← pow_mul] at this
  have w857491 : ∀ n : ℕ, ∀ u ∈ v017302, β (u + (n * m : ℕ)) = v089970 (T ^ n).1 (β u) := fun n u h => by
    induction n with
    | zero => rw [zero_mul, Nat.cast_zero, add_zero]; exact (v834731 _).symm
    | succ n ih => rw [Nat.succ_mul, Nat.cast_add, ← add_assoc, p _ (w645110 u h _), ih, pow_succ']; exact (w963817 _ _ _).symm
  have i0 := mp w056380
  have rc : w470272 D β → T = 1 := fun ⟨B, h⟩ => by
    obtain ⟨B', w747348, w583709, w462446⟩ : ∃ B' : ℝ, 2 ≤ B' ∧ 2 ^ c ≤ B' ∧ B ≤ B' :=
      ⟨max 2 (max (2 ^ c) B), le_max_left _ _, le_max_of_le_right (le_max_left _ _), le_max_of_le_right (le_max_right _ _)⟩
    obtain ⟨y, ⟨γ, g1, g2⟩, w223984⟩ := (h.and_eventually (eventually_gt_atTop
      (2 * ((w717340 D.n (B' ^ c')).toFinset.card * m : ℕ) : ℝ))).exists
    have w253539 : 0 < y := lt_of_le_of_lt (by positivity) w223984
    have w096572 : (y : ℂ) * I ∈ v017302 := by simpa [v017302] using w253539
    lift γ to D.w499190 3 using g1
    obtain ⟨j, -, k, -, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (_ + 1))
      (t := (w717340 D.n (B' ^ c')).toFinset) (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
      (f := fun j => (γ * T ^ j * γ⁻¹).1.1) fun j hj => by
        have l : ((j * m : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 (Nat.mul_le_mul_right m (Nat.le_of_lt_succ (Finset.mem_range.1 hj)))
        have := w829259 γ (ha y (y / 2) 2 (y * I + (j * m : ℕ)) (by positivity) (by
          rw [add_sub_cancel_left, norm_natCast]; linarith) (by linarith))
        exact (w717340 _ _).mem_toFinset.2 ((((((he _ (w893910 γ (mp w096572))).2 _ (w893910 γ (mp (w645110 _ w096572 _)))).2 _ this).2 B' w747348 w583709
          (g2.trans w462446)).2 _ (γ * T ^ j * γ⁻¹).2 (by
            rw [w857491 j _ w096572, Subgroup.coe_mul, Subgroup.coe_mul, w963817, w963817, Subgroup.coe_inv, w303234])).1)
    obtain ⟨C, hC⟩ := ((not_not.1 (mt injective_pow_iff_not_isOfFinOrder.2 fun i => ne (i (mul_left_cancel (mul_right_cancel
      (Subtype.ext (Units.ext e) : γ * T ^ j * γ⁻¹ = γ * T ^ k * γ⁻¹)))))).finite_powers.image
        fun A : D.w499190 3 => ‖fun i j => A.1.1 i j‖).bddAbove
    exact Subtype.ext (Units.ext ((un _ T.1.1 C 0 w748634 fun n i j => by
      rw [pow_zero, mul_one]
      exact ((norm_le_pi_norm _ j).trans (norm_le_pi_norm (fun i j => (T ^ n).1.1 i j) i)).trans (hC ⟨_, ⟨n, rfl⟩, rfl⟩)).2 rfl))
  have w855738 : T = 1 → ∃ b, w977758 D β b ∧ Eqv D ((m + 2) ^ (6 * c)) (β I) b := fun h => by
    have m1 : (0 : ℝ) < m := Nat.cast_pos.2 m0
    obtain ⟨β', a1, a2, a3, w560602⟩ := w443008 m1 mp w464246 fun u hu => (p u hu).trans (h ▸ v834731 _)
    have z := a1 (mem_ball_self one_pos)
    refine ⟨β' 0, ⟨z, (a3.tendsto.comp (((qParam_tendsto m1).mono_right nhdsWithin_le_nhds).comp (tendsto_comap_iff.2
      (tendsto_id.congr fun y => by simp)))).congr' ((eventually_gt_atTop 0).mono fun y h => w560602 _ (by simpa [v017302] using h))⟩, ?_⟩
    have w087246 := norm_qParam_lt_one m1 w056380
    have := hc β' 0 1 a1 a2 _ (mem_ball_zero_iff.2 w087246)
    rw [w560602 _ w056380, sub_zero] at this
    refine w318824 i0 z ((pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) ?_ c).trans (pow_le_pow_right₀ (by linarith)
      (by omega))) (w203570 this)
    have k : ‖qParam m I‖ * (1 / m + 1) ≤ 1 := by
      rw [norm_qParam, I_im, mul_one]
      refine (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← add_div]
      exact Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_gt_three]) m1.le)
    rw [div_add_one m1.ne', ← mul_div_assoc, div_le_one m1] at k
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine ⟨(un _ T.1.1 ((‖β I‖ + (m + 2) ^ (6 * c) + 2) ^ c') (6 * c * c') w748634 fun n => ?_).1, fun h => (w855738 h).imp fun _ h => h.1,
    rc, p I w056380 ▸ E m, fun b hb => ?_⟩
  · have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have m1 : (0 : ℝ) ≤ m := m.cast_nonneg
    have n1 : (1 : ℝ) ≤ (n + 1) ^ (6 * c) := one_le_pow₀ (by linarith)
    have w570428 : (0 : ℝ) ≤ (m + 2) ^ (6 * c) := by positivity
    have w074350 := norm_nonneg (β I)
    have w809400 := le_mul_of_one_le_right (show 0 ≤ ‖β I‖ + (m + 2) ^ (6 * c) + 2 by positivity) n1
    rw [pow_mul _ (6 * c), ← mul_pow]
    refine ((((((he _ i0).2 _ (mp (w645110 _ w056380 _))).2 _ (E (n * m))).2 _ (le_trans (by linarith) w809400) ?_
      (le_trans (by linarith) w809400)).2 _ (T ^ n).2 (w857491 n I w056380)).1 :)
    calc _ ≤ (((m : ℝ) + 2) * (n + 1)) ^ (6 * c) := pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) _
      _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨b', h1, h2⟩ := w855738 (rc ⟨‖b‖ + 1, ((hb.2.norm.eventually_lt_const (lt_add_one _)).mono fun y h =>
      ⟨1, one_mem _, by rw [v834731]; exact h.le⟩).frequently⟩)
    exact tendsto_nhds_unique h1.2 hb.2 ▸ h2

end w581521.w399875.w497977
