import P.M61363

noncomputable section

open Metric Set Filter Topology

namespace w439130.w772194

private lemma w612280 {M : ℕ} (p : MvPolynomial (Fin M) ℂ) :
    ContDiff ℂ 1 fun v : v506607 M => MvPolynomial.eval v p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℂ 1 fun _ : v506607 M => c)
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℂ ℂ i)

private lemma w310208 {M e : ℕ} {p : MvPolynomial (Fin M) ℂ} (hp : p.IsHomogeneous e)
    (c : ℂ) (v : v506607 M) : MvPolynomial.eval (c • v) p = c ^ e * MvPolynomial.eval v p := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have w795580 : ∑ i ∈ d.support, d i = e := by
    have := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [w795580]
  ring

private lemma w970712 {N : ℕ} (v : v506607 N) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h0 : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity
  have hle : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Real.le_sqrt (norm_nonneg _) h0]
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := by gcongr
    _ = w142498 v := Real.sq_sqrt h0

private lemma w975710 {N : ℕ} (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  unfold w142498
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma w035325 {N : ℕ} (v : v506607 N) : star v ⬝ᵥ v = (w142498 v : ℂ) := by
  unfold w142498 dotProduct
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.conj_mul']

private lemma w736067 {N : ℕ} {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp w573381
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w304483 {N : ℕ} (y V : v506607 N) (c : ℂ) : w189011 y (c • V) = ‖c‖ ^ 2 * w189011 y V := by
  have h1 : w142498 (c • V) = ‖c‖ ^ 2 * w142498 V := by
    unfold w142498
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_pow]
  unfold w189011
  rw [h1, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma w622824 (hG : w915377) {N : ℕ} {X F : ℂ → v506607 N} {q : ℂ → ℂ}
    (hX : X =ᶠ[𝓝 0] fun z => q z • F z) (hq : DifferentiableAt ℂ q 0) (w190203 : q 0 ≠ 0)
    (hF : DifferentiableAt ℂ F 0) (hF0 : F 0 ≠ 0) :
    w189011 (X 0) (deriv X 0) = w189011 (F 0) (deriv F 0) := by
  have h0 : X 0 = q 0 • F 0 := hX.eq_of_nhds
  have hd : deriv X 0 = q 0 • deriv F 0 + deriv q 0 • F 0 := by
    rw [hX.deriv_eq]
    exact (hq.hasDerivAt.smul hF.hasDerivAt).deriv
  rw [h0, hd]
  exact (((hG N 0).2 (F 0) hF0).2 (deriv F 0)).2.2.2 (q 0) (deriv q 0) w190203

private lemma w363891 (hG : w915377) {M N e : ℕ} (b : Fin N → MvPolynomial (Fin M) ℂ)
    (hb : ∀ i, (b i).IsHomogeneous e) {G : ℂ → v506607 M} (w779249 : DifferentiableAt ℂ G 0) (w736210 : G 0 ≠ 0)
    (hbG : (fun l => MvPolynomial.eval (G 0) (b l)) ≠ 0) :
    w189011 (fun l => MvPolynomial.eval (G 0) (b l)) (deriv (fun z l => MvPolynomial.eval (G z) (b l)) 0) ≤
      N * ‖fderiv ℂ (fun v : v506607 M => fun l => MvPolynomial.eval v (b l)) (G 0)‖ ^ 2 * w142498 (G 0) /
        w142498 (fun l => MvPolynomial.eval (G 0) (b l)) * w189011 (G 0) (deriv G 0) := by
  set w139207 : v506607 M → v506607 N := fun v l => MvPolynomial.eval v (b l) with w351435
  set v := G 0 with w573381
  set L := fderiv ℂ w139207 v with hL
  have w536209 : ContDiff ℂ 1 w139207 := contDiff_pi.2 fun l => w612280 (b l)
  have w747372 : Differentiable ℂ w139207 := w536209.differentiable (by norm_num)
  set κ : ℂ := -(star v ⬝ᵥ deriv G 0) / (w142498 v : ℂ) with hκ
  set c : ℂ → ℂ := fun z => 1 + κ * z with hc
  set W : v506607 M := deriv G 0 + κ • v with hW
  have hcd : HasDerivAt c κ 0 := by
    have h := ((hasDerivAt_id (0 : ℂ)).const_mul κ).const_add 1
    convert h using 1
    · rfl
    · simp
  have w112793 : HasDerivAt (fun z => c z • G z) W 0 := by
    have h := hcd.smul w779249.hasDerivAt
    have e : c 0 • deriv G 0 + κ • G 0 = W := by simp [hc, hW, w573381]
    rw [e] at h
    exact h
  have w261015 : HasDerivAt (fun z => w139207 (c z • G z)) (L W) 0 := by
    have h1 := (w747372 v).hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℂ)) w112793 (by simp [hc, w573381])
    exact h1
  have w471027 : (fun z => w139207 (c z • G z)) = fun z => c z ^ e • w139207 (G z) := by
    funext z l
    simp [w351435, w310208 (hb l)]
  have w995398 : DifferentiableAt ℂ (fun z => w139207 (G z)) 0 := (w747372 _).comp (0 : ℂ) w779249
  have hF0 : w139207 (G 0) ≠ 0 := hbG
  have w563147 : w189011 (w139207 (G 0)) (deriv (fun z => w139207 (G z)) 0) = w189011 (w139207 (G 0)) (L W) := by
    have := w622824 hG (X := fun z => w139207 (c z • G z)) (F := fun z => w139207 (G z))
      (q := fun z => c z ^ e) (Filter.EventuallyEq.of_eq w471027) (hcd.differentiableAt.pow e) (by simp [hc]) w995398 hF0
    rw [← this, w261015.deriv]
    simp [hc]
  have w961853 : 0 < w142498 v := w736067 w736210
  have w404196 : 0 < w142498 (w139207 (G 0)) := w736067 hF0
  have w118788 : star v ⬝ᵥ W = 0 := by
    rw [hW, dotProduct_add, dotProduct_smul, w035325, hκ, smul_eq_mul]
    have : (w142498 v : ℂ) ≠ 0 := by exact_mod_cast w961853.ne'
    field_simp
    ring
  have w784762 : w189011 v W = w142498 W / w142498 v := by
    unfold w189011
    rw [w118788, norm_zero]
    field_simp
    ring
  have hinv : w189011 v W = w189011 v (deriv G 0) := by
    have := (((hG M 0).2 v w736210).2 (deriv G 0)).2.2.2 1 κ one_ne_zero
    simpa [hW] using this
  have hbound : w189011 (w139207 (G 0)) (L W) ≤ w142498 (L W) / w142498 (w139207 (G 0)) :=
    (((hG N 0).2 (w139207 (G 0)) hF0).2 (L W)).2.2.1
  have w676101 : w142498 (L W) ≤ N * ‖L‖ ^ 2 * w142498 W := by
    calc w142498 (L W) ≤ N * ‖L W‖ ^ 2 := w975710 _
      _ ≤ N * (‖L‖ ^ 2 * ‖W‖ ^ 2) := by
          gcongr
          rw [← mul_pow]
          gcongr
          exact L.le_opNorm W
      _ ≤ N * (‖L‖ ^ 2 * w142498 W) := by gcongr; exact w970712 W
      _ = N * ‖L‖ ^ 2 * w142498 W := by ring
  have w858299 : w142498 W = w142498 v * w189011 v (deriv G 0) := by
    rw [← hinv, w784762]; field_simp
  show w189011 (w139207 (G 0)) (deriv (fun z => w139207 (G z)) 0) ≤ N * ‖L‖ ^ 2 * w142498 v / w142498 (w139207 (G 0)) * w189011 v (deriv G 0)
  rw [w563147]
  calc w189011 (w139207 (G 0)) (L W) ≤ w142498 (L W) / w142498 (w139207 (G 0)) := hbound
    _ ≤ N * ‖L‖ ^ 2 * w142498 W / w142498 (w139207 (G 0)) := by gcongr
    _ = N * ‖L‖ ^ 2 * w142498 v / w142498 (w139207 (G 0)) * w189011 v (deriv G 0) := by rw [w858299]; ring

private lemma w026129 {M : ℕ} {S : Set (v506607 M)} (hS : w161815 S) {Y : ℂ → v506607 M}
    (hY : DifferentiableOn ℂ Y (ball 0 1)) (w052208 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ insert 0 S) (w597482 : Y 0 ≠ 0) :
    ∃ (G : ℂ → v506607 M) (p : ℂ → ℂ), DifferentiableOn ℂ G (ball 0 (1 / 2)) ∧
      (∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) ∧ G 0 = Y 0 ∧ DifferentiableAt ℂ p 0 ∧ p 0 = 1 ∧
        Y =ᶠ[𝓝 0] fun z => p z • G z := by
  set U : Set ℂ := closedBall 0 (1 / 2) with hU
  have w109544 : U ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have w817816 : AnalyticOnNhd ℂ Y (ball 0 1) := hY.analyticOnNhd isOpen_ball
  have w274833 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w461170 : ContinuousAt Y 0 := (w817816 0 w274833).continuousAt
  have w172686 : MeromorphicOn Y (ball 0 1) := w817816.meromorphicOn
  have w610397 : meromorphicOrderAt Y 0 ≠ ⊤ := by
    rw [meromorphicOrderAt_ne_top_iff_eventually_ne_zero (w172686 0 w274833)]
    exact nhdsWithin_le_nhds (w461170.eventually_ne w597482)
  have w472461 : ∀ u : U, meromorphicOrderAt Y u ≠ ⊤ := fun u =>
    w172686.meromorphicOrderAt_ne_top_of_isPreconnected (convex_ball (0 : ℂ) 1).isPreconnected w274833 (w109544 u.2) w610397
  obtain ⟨g, hga, hgne, w566702⟩ := (w172686.mono_set w109544).extract_zeros_poles w472461
    ((MeromorphicOn.divisor Y U).finiteSupport (isCompact_closedBall 0 (1 / 2)))
  set P : ℂ → ℂ := ∏ᶠ u, (· - u) ^ MeromorphicOn.divisor Y U u
  have hnz : Y ⁻¹' {0}ᶜ ∈ codiscreteWithin U :=
    codiscreteWithin_mono w109544 (w817816.preimage_zero_mem_codiscreteWithin w597482 w274833
      ⟨⟨0, w274833⟩, (convex_ball (0 : ℂ) 1).isPreconnected⟩)
  set T : Set ℂ := {z | Y z = (P • g) z} ∩ Y ⁻¹' {0}ᶜ
  have hT : T ∈ codiscreteWithin U := Filter.inter_mem w566702 hnz
  have w270907 : ∀ z ∈ ball (0 : ℂ) (1 / 2), ∀ᶠ w in 𝓝[≠] z, w ∈ T ∧ w ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have w453528 : z ∈ U := ball_subset_closedBall hz
    have h1 := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hT) z w453528
    have h2 : U ∈ 𝓝[≠] z := nhdsWithin_le_nhds (mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall)
    have h3 : ball (0 : ℂ) 1 ∈ 𝓝[≠] z := nhdsWithin_le_nhds (isOpen_ball.mem_nhds (w109544 w453528))
    filter_upwards [h1, h2, h3] with w hw1 w503105 w466624
    refine ⟨?_, w466624⟩
    rcases hw1 with hw1 | hw1
    · exact hw1
    · exact absurd w503105 hw1
  have w044020 : ∀ z ∈ ball (0 : ℂ) (1 / 2), g z ∈ S := by
    intro z hz
    have w453528 : z ∈ U := ball_subset_closedBall hz
    have w000881 : ∀ᶠ w in 𝓝[≠] z, g w ∈ insert 0 S := by
      filter_upwards [w270907 z hz] with w ⟨⟨hw1, w503105⟩, w466624⟩
      have w638798 : Y w ≠ 0 := w503105
      have w121965 : Y w = P w • g w := hw1
      have w106157 : P w ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at w121965
        exact w638798 w121965
      have w052208 : Y w ∈ S := ((w052208 w w466624).resolve_left w638798)
      have : g w = (P w)⁻¹ • Y w := by rw [w121965, smul_smul, inv_mul_cancel₀ w106157, one_smul]
      rw [this]
      exact Or.inr (hS.2.2 _ w052208 _ (inv_ne_zero w106157))
    have hmem : g z ∈ insert 0 S :=
      hS.2.1.mem_of_tendsto ((hga z w453528).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) w000881
    exact hmem.resolve_left (hgne ⟨z, w453528⟩)
  have w362238 : (0 : ℂ) ∈ U := mem_closedBall_self (by norm_num)
  have w035723 : (0 : ℂ) ∈ ball (0 : ℂ) (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (hgne ⟨0, w362238⟩)
  have w800943 : ContinuousAt g 0 := (hga 0 w362238).continuousAt
  have w716476 : DifferentiableAt ℂ g 0 := (hga 0 w362238).differentiableAt
  have w673237 : DifferentiableAt ℂ Y 0 := (w817816 0 w274833).differentiableAt
  set p₀ : ℂ → ℂ := fun z => Y z i / g z i
  have hgi : ∀ᶠ w in 𝓝 (0 : ℂ), g w i ≠ 0 :=
    ((continuous_apply i).continuousAt.comp w800943).eventually_ne hi
  have w181202 : DifferentiableAt ℂ p₀ 0 :=
    (differentiableAt_pi.1 w673237 i).div (differentiableAt_pi.1 w716476 i) hi
  have w986768 : Y =ᶠ[𝓝[≠] 0] fun z => p₀ z • g z := by
    filter_upwards [w270907 0 w035723, nhdsWithin_le_nhds hgi] with w ⟨⟨hw1, _⟩, _⟩ hwi
    have w121965 : Y w = P w • g w := hw1
    have w721131 : Y w i = P w * g w i := by rw [w121965]; rfl
    have : p₀ w = P w := by simp only [p₀]; rw [w721131, mul_div_cancel_right₀ _ hwi]
    rw [this, w121965]
  have hN : Y =ᶠ[𝓝 0] fun z => p₀ z • g z :=
    (w461170.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (w181202.continuousAt.smul w800943)).1 w986768
  have w234304 : Y 0 = p₀ 0 • g 0 := hN.eq_of_nhds
  have hc : p₀ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at w234304
    exact w597482 w234304
  refine ⟨fun z => p₀ 0 • g z, fun z => p₀ z / p₀ 0, ?_, ?_, w234304.symm, w181202.div_const _, div_self hc, ?_⟩
  · show DifferentiableOn ℂ (p₀ 0 • g) _
    exact ((hga.differentiableOn).mono ball_subset_closedBall).const_smul _
  · intro z hz
    exact hS.2.2 _ (w044020 z hz) _ hc
  · filter_upwards [hN] with w hw
    rw [hw, smul_smul, div_mul_cancel₀ _ hc]

private lemma w418123 {M : ℕ} {S : Set (v506607 M)} {D : ℝ}
    (hD : ∀ X : ℂ → v506607 M, DifferentiableOn ℂ X (ball 0 1) → (∀ z ∈ ball (0 : ℂ) 1, X z ∈ S) →
      w189011 (X 0) (deriv X 0) ≤ D)
    {G : ℂ → v506607 M} (hG : DifferentiableOn ℂ G (ball 0 (1 / 2))) (w707638 : ∀ z ∈ ball (0 : ℂ) (1 / 2), G z ∈ S) :
    w189011 (G 0) (deriv G 0) ≤ 4 * D := by
  have hmaps : ∀ w ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * w ∈ ball (0 : ℂ) (1 / 2) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw ⊢
    rw [norm_mul]
    norm_num
    linarith
  have w512847 : DifferentiableOn ℂ (fun w => G ((1 / 2 : ℂ) * w)) (ball 0 1) :=
    hG.comp (differentiableOn_id.const_mul _) hmaps
  have w736210 : DifferentiableAt ℂ G 0 := hG.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have h := hD _ w512847 fun w hw => w707638 _ (hmaps w hw)
  have hd : deriv (fun w => G ((1 / 2 : ℂ) * w)) 0 = (1 / 2 : ℂ) • deriv G 0 := by
    rw [deriv_comp_mul_left]
    simp
  simp only [mul_zero, hd, w304483] at h
  norm_num at h
  linarith

theorem w090852 : w931227 := by
  intro hG hB N n M e C S a b h hS w523388 he hb hab y hy hhy
  obtain ⟨w557457, w868476⟩ := hB M S hS w523388
  set A : v506607 N → v506607 M := fun x i => MvPolynomial.eval x (a i)
  set w139207 : v506607 M → v506607 N := fun v l => MvPolynomial.eval v (b l)
  have w057948 : ContDiff ℂ 1 A := contDiff_pi.2 fun i => w612280 (a i)
  have w259668 : ContDiff ℂ 1 w139207 := contDiff_pi.2 fun l => w612280 (b l)
  have w061861 : ContDiff ℂ 1 fun x : v506607 N => MvPolynomial.eval x h := w612280 h
  have hBA : ∀ x ∈ C.w715738, w139207 (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [w139207, A] using (hab x hx).2 l
  have w354103 : w139207 0 = 0 := funext fun l => by
    have := w310208 (hb l) 0 0
    simpa [w139207, zero_pow he.ne'] using this
  have w035842 : ∀ {k : ℕ}, Continuous fun v : v506607 k => w142498 v := fun {k} => by
    unfold w142498; fun_prop
  set K : v506607 M → ℝ := fun v => N * ‖fderiv ℂ w139207 v‖ ^ 2 * w142498 v / w142498 (w139207 v)
  have w040382 : w139207 (A y) ≠ 0 := by rw [hBA y hy]; exact smul_ne_zero hhy hy.1
  have hKc : ContinuousAt K (A y) := by
    have h1 : Continuous (fderiv ℂ w139207) := w259668.continuous_fderiv one_ne_zero
    refine ContinuousAt.div ?_ (w035842.comp w259668.continuous).continuousAt (w736067 w040382).ne'
    exact ((continuousAt_const.mul ((continuous_norm.comp h1).pow 2).continuousAt).mul w035842.continuousAt)
  have w000881 : ∀ᶠ x in 𝓝 y, K (A x) ≤ K (A y) + 1 ∧ MvPolynomial.eval x h ≠ 0 := by
    have h1 : ∀ᶠ v in 𝓝 (A y), K v < K (A y) + 1 := hKc.eventually (gt_mem_nhds (lt_add_one _))
    exact (w057948.continuous.continuousAt.eventually h1 |>.mono fun x hx => hx.le).and
      (w061861.continuous.continuousAt.eventually_ne hhy)
  have w724563 : ∀ {k : ℕ} (v : v506607 k), 0 ≤ w142498 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have hK0 : 0 ≤ K (A y) + 1 := by
    have : 0 ≤ K (A y) := div_nonneg (mul_nonneg (by positivity) (w724563 _)) (w724563 _)
    linarith
  refine ⟨(K (A y) + 1) * (4 * w557457), ?_⟩
  filter_upwards [w000881] with x ⟨hxK, hxh⟩
  intro X hX w966046
  have w289992 : x ∈ C.w715738 := w966046 ▸ hX.2 0 (mem_ball_self one_pos)
  have w948063 : DifferentiableOn ℂ (fun z => A (X z)) (ball 0 1) :=
    (w057948.differentiable one_ne_zero).comp_differentiableOn hX.1
  have w052208 : ∀ z ∈ ball (0 : ℂ) 1, A (X z) ∈ insert 0 S := fun z hz => (hab (X z) (hX.2 z hz)).1
  have w597482 : A (X 0) ≠ 0 := by
    intro h0
    have h1 : w139207 (A x) = 0 := by rw [← w966046, h0, w354103]
    rw [hBA x w289992] at h1
    exact smul_ne_zero hxh w289992.1 h1
  obtain ⟨G, p, w779249, w707638, w736210, hpd, hp0, w439650⟩ := w026129 hS w948063 w052208 w597482
  have w042445 : DifferentiableAt ℂ G 0 := w779249.differentiableAt (ball_mem_nhds 0 (by norm_num))
  have w352625 : DifferentiableAt ℂ X 0 := hX.1.differentiableAt (ball_mem_nhds 0 one_pos)
  have w091380 : G 0 = A x := by rw [w736210, w966046]
  have w106183 : G 0 ≠ 0 := w736210 ▸ w597482
  have hF0 : w139207 (G 0) = MvPolynomial.eval x h • x := by rw [w091380, hBA x w289992]
  have w658689 : w139207 (G 0) ≠ 0 := hF0 ▸ smul_ne_zero hxh w289992.1
  have w995398 : DifferentiableAt ℂ (fun z => w139207 (G z)) 0 := (w259668.differentiable one_ne_zero (G 0)).comp 0 w042445
  have w903205 : DifferentiableAt ℂ (fun z => MvPolynomial.eval (X z) h) 0 :=
    (w061861.differentiable one_ne_zero (X 0)).comp 0 w352625
  have w367809 : MvPolynomial.eval (X 0) h ≠ 0 := w966046 ▸ hxh
  have w146431 : DifferentiableAt ℂ (fun z => p z ^ e / MvPolynomial.eval (X z) h) 0 := (hpd.pow e).div w903205 w367809
  have w190203 : p 0 ^ e / MvPolynomial.eval (X 0) h ≠ 0 := by simp [hp0, w367809]
  have w984751 : X =ᶠ[𝓝 0] fun z => (p z ^ e / MvPolynomial.eval (X z) h) • w139207 (G z) := by
    filter_upwards [w439650, w903205.continuousAt.eventually_ne w367809, ball_mem_nhds (0 : ℂ) one_pos] with z hz w355847 hzb
    have h1 : w139207 (A (X z)) = MvPolynomial.eval (X z) h • X z := hBA (X z) (hX.2 z hzb)
    have h2 : w139207 (A (X z)) = p z ^ e • w139207 (G z) := by
      rw [hz]; funext l; simp [w139207, w310208 (hb l)]
    rw [h2] at h1
    rw [div_eq_mul_inv, mul_comm, mul_smul, h1, smul_smul, inv_mul_cancel₀ w355847, one_smul]
  have w586911 := w622824 hG w984751 w146431 w190203 w995398 w658689
  have w651658 := w363891 hG b hb w042445 w106183 w658689
  have step3 := w418123 w868476 w779249 w707638
  have w001537 : 0 ≤ w189011 (G 0) (deriv G 0) := (((hG M 0).2 (G 0) w106183).2 (deriv G 0)).2.1
  calc w189011 x (deriv X 0) = w189011 (w139207 (G 0)) (deriv (fun z => w139207 (G z)) 0) := w966046 ▸ w586911
    _ ≤ K (G 0) * w189011 (G 0) (deriv G 0) := w651658
    _ ≤ (K (A y) + 1) * w189011 (G 0) (deriv G 0) := mul_le_mul_of_nonneg_right (w091380 ▸ hxK) w001537
    _ ≤ (K (A y) + 1) * (4 * w557457) := mul_le_mul_of_nonneg_left step3 hK0

end w439130.w772194
