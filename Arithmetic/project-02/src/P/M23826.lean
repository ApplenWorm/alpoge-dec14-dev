import P.M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w494574.w561867
open w823593

variable {k d : ℕ}

private lemma w728820 (hP : w734492) (hk : 0 < k) (u : w209440 k d) (T y : ℂ)
    (hs : (u.F T).Separable) (hr : (u.F T).IsRoot y) :
    ∃ (σ : w209440 k d × ℂ → ℂ) (N : Set (w209440 k d × ℂ)) (ε : ℝ), 0 < ε ∧ IsOpen N ∧ (u, T) ∈ N ∧
      ContinuousOn σ N ∧ σ (u, T) = y ∧ ∀ p ∈ N, (p.1.F p.2).Separable ∧ (p.1.F p.2).IsRoot (σ p) ∧
        ‖σ p - y‖ < ε / 2 ∧ ∀ y', (p.1.F p.2).IsRoot y' → ‖y' - y‖ < ε → y' = σ p := by
  obtain ⟨hcov, w419374, -⟩ := hP k d hk
  let E := {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let e₀ : E := ⟨((u, T), y), hr⟩
  obtain ⟨e, he₀, hfe⟩ := hcov.isLocalHomeomorphOn e₀ hs
  obtain ⟨t, ht, hte⟩ := isOpen_induced_iff.1 e.open_source
  have ht₀ : ((u, T), y) ∈ t := by
    have : e₀ ∈ Subtype.val ⁻¹' t := hte ▸ he₀
    exact this
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ht _ ht₀
  have w424751 : ∀ q ∈ e.source, (e q) = q.1.1 := fun q _ => by rw [← hfe]
  have hsymm : ∀ p ∈ e.target, (e.symm p).1.1 = p := fun p hp => by
    rw [← w424751 _ (e.map_target hp), e.right_inv hp]
  set σ : w209440 k d × ℂ → ℂ := fun p => (e.symm p).1.2 with w978826
  have w617200 : ContinuousOn σ e.target :=
    (by fun_prop : Continuous fun q : E => q.1.2).comp_continuousOn e.continuousOn_symm
  have hT : (u, T) ∈ e.target := by
    have := e.map_source he₀
    rwa [w424751 _ he₀] at this
  have w940100 : σ (u, T) = y := by
    have : e.symm (e e₀) = e₀ := e.left_inv he₀
    rw [w424751 _ he₀] at this
    show (e.symm (u, T)).1.2 = y
    rw [this]
  set N₀ := e.target ∩ ball (u, T) ε ∩ {w | (w.1.F w.2).Separable}
  have hN₀ : IsOpen N₀ := (e.open_target.inter isOpen_ball).inter w419374
  refine ⟨σ, N₀ ∩ σ ⁻¹' ball y (ε / 2), ε, hε, (w617200.mono (inter_subset_left.trans inter_subset_left)).isOpen_inter_preimage hN₀ isOpen_ball,
    ⟨⟨⟨hT, mem_ball_self hε⟩, hs⟩, by simp [w940100, hε]⟩,
    w617200.mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)), w940100,
    fun p hp => ?_⟩
  obtain ⟨⟨⟨w167635, hpb⟩, hps⟩, w559541⟩ := hp
  have w432456 : (p.1.F p.2).IsRoot (σ p) := by
    have := (e.symm p).2
    rwa [hsymm p w167635] at this
  refine ⟨?_, w432456, by simpa [dist_eq_norm] using w559541, fun y' hy' hdy => ?_⟩
  · exact hps
  · let q : E := ⟨(p, y'), hy'⟩
    have hq : q ∈ e.source := by
      have : q.1 ∈ t := hball (by
        rw [mem_ball, Prod.dist_eq, max_lt_iff]
        exact ⟨hpb, by simpa [dist_eq_norm] using hdy⟩)
      rw [← hte]; exact this
    have h1 : e.symm (e q) = q := e.left_inv hq
    rw [w424751 _ hq] at h1
    change e.symm p = q at h1
    show y' = (e.symm p).1.2
    rw [h1]

private lemma w038275 (hP : w734492) (hk : 0 < k) (u : w209440 k d) (x : ℝ) :
    ∀ᶠ b in 𝓝[≠] x, ∀ t, w799124 u b t := by
  have hfin : {T | ¬(u.F T).Separable}.Finite := ((hP k d hk).2.2 u).2.1
  have hB : (Complex.re '' {T | ¬(u.F T).Separable} \ {x})ᶜ ∈ 𝓝 x :=
    ((hfin.image _).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hB, self_mem_nhdsWithin] with b hb hbx t
  by_contra w373821
  exact hb ⟨⟨⟨b, t⟩, w373821, rfl⟩, hbx⟩

private lemma w541694 (S : Frame k d) {u : w209440 k d} {a : ℝ} (h : ℝ) (ha : ∀ t, w799124 u a t) (j : Fin k) :
    (u.F ⟨a, h⟩).IsRoot (S.Y j (u, a, h)) := by
  have hm := (S.line u a h ha).1.mapsTo (mem_univ j)
  rw [mem_rootSet] at hm
  simpa [IsRoot, coe_aeval_eq_eval] using hm.2

private lemma w100315 (S : Frame k d) {u : w209440 k d} {a h : ℝ} {y : ℂ} (ha : ∀ t, w799124 u a t)
    (hy : (u.F ⟨a, h⟩).IsRoot y) : ∃ j, S.Y j (u, a, h) = y := by
  have hm : y ∈ (u.F ⟨a, h⟩).rootSet ℂ :=
    mem_rootSet.2 ⟨(ha h).ne_zero, by simpa [coe_aeval_eq_eval] using hy⟩
  obtain ⟨j, -, hj⟩ := (S.line u a h ha).1.surjOn hm
  exact ⟨j, hj⟩

private lemma w504868 : Continuous fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ) := by
  have : (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := by
    funext p; apply Complex.ext <;> simp
  rw [this]; fun_prop

theorem w489220 : w919498 := by
  intro C k d S u hk z hz
  obtain ⟨-, hsep, w432456⟩ := hz
  obtain ⟨σ, N, ε, hε, w194282, hN, w617200, w401600, w291740⟩ := w728820 C.w972456 hk u z.1 z.2 hsep w432456
  set x₀ := z.1.re with hx₀
  set h := z.1.im with hh
  set L : ℝ → w209440 k d × ℂ := fun x => (u, ⟨x, h⟩) with w842274
  have hLc : Continuous L := continuous_const.prodMk (w504868.comp (continuous_id.prodMk continuous_const))
  have w706792 : L x₀ = (u, z.1) := by simp [w842274, hx₀, hh]
  obtain ⟨ρ, hρ, w821099⟩ := Metric.eventually_nhds_iff.1 (hLc.tendsto x₀ (w706792 ▸ w194282.mem_nhds hN))
  have hright : ∀ᶠ b in 𝓝[>] x₀, ∀ t, w799124 u b t :=
    (w038275 C.w972456 hk u x₀).filter_mono (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  obtain ⟨c, hc, w906234⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hright
  set c' := min c (x₀ + ρ / 2) with hc'
  have w063300 : x₀ < c' := lt_min hc (by linarith)
  have hI : ∀ b ∈ Ioo x₀ c', (∀ t, w799124 u b t) ∧ L b ∈ N := fun b hb =>
    ⟨w906234 ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩, w821099 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hb.1, hb.2, min_le_right c (x₀ + ρ / 2)])⟩
  have w907230 : ∀ b ∈ Ioo x₀ c', ∃ j, S.Y j (u, b, h) = σ (L b) := fun b hb =>
    w100315 S (hI b hb).1 (w291740 _ (hI b hb).2).2.1
  classical
  let J : ℝ → Fin k := fun b => if hb : ∃ j, S.Y j (u, b, h) = σ (L b) then hb.choose else ⟨0, hk⟩
  have w513829 : ∀ b ∈ Ioo x₀ c', S.Y (J b) (u, b, h) = σ (L b) := fun b hb => by
    simp only [J, dite_eq_left (w907230 b hb)]; exact (w907230 b hb).choose_spec
  have w218904 : ∀ b₀ ∈ Ioo x₀ c', ∀ᶠ b in 𝓝 b₀, J b = J b₀ := fun b₀ hb₀ => by
    have hY : ContinuousAt (fun b : ℝ => S.Y (J b₀) (u, b, h)) b₀ :=
      ((S.line u b₀ h (hI b₀ hb₀).1).2.1 (J b₀)).comp (f := fun b : ℝ => (u, b, h)) (by fun_prop)
    have w107972 : S.Y (J b₀) (u, b₀, h) ∈ ball z.2 ε := by
      rw [mem_ball, dist_eq_norm, w513829 b₀ hb₀]; linarith [(w291740 _ (hI b₀ hb₀).2).2.2.1]
    filter_upwards [hY.eventually (isOpen_ball.mem_nhds w107972), isOpen_Ioo.mem_nhds hb₀] with b hb w577920
    have h1 : S.Y (J b₀) (u, b, h) = σ (L b) :=
      (w291740 _ (hI b w577920).2).2.2.2 _ (w541694 S h (hI b w577920).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b w577920).1).1.injOn (mem_univ _) (mem_univ _) ((w513829 b w577920).trans h1.symm)
  have w380577 : ContinuousOn J (Ioo x₀ c') := fun b hb =>
    ContinuousAt.continuousWithinAt (tendsto_const_nhds.congr' ((w218904 b hb).mono fun _ h => h.symm))
  set b₁ := (x₀ + c') / 2 with w398912
  have hb₁ : b₁ ∈ Ioo x₀ c' := ⟨by rw [w398912]; linarith, by rw [w398912]; linarith⟩
  set v := J b₁
  have w573381 : ∀ b ∈ Ioo x₀ c', S.Y v (u, b, h) = σ (L b) := fun b hb => by
    rw [show v = J b from isPreconnected_Ioo.constant w380577 hb₁ hb]; exact w513829 b hb
  have w363338 : w176398 S u z v := by
    have hlim : Tendsto (σ ∘ L) (𝓝 x₀) (𝓝 z.2) := by
      have := (w617200.continuousAt (w194282.mem_nhds hN)).tendsto.comp (hLc.tendsto x₀)
      rwa [w401600] at this
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT w063300] with b hb
    exact (w573381 b hb).symm
  have huniq : ∀ v', w176398 S u z v' → v' = v := fun v' hv' => by
    obtain ⟨b, hb, w577920⟩ := ((hv'.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))).and
      (Ioo_mem_nhdsGT w063300)).exists
    have h1 : S.Y v' (u, b, h) = σ (L b) :=
      (w291740 _ (hI b w577920).2).2.2.2 _ (w541694 S h (hI b w577920).1 _) (by simpa [dist_eq_norm] using hb)
    exact (S.line u b h (hI b w577920).1).1.injOn (mem_univ _) (mem_univ _) (h1.trans (w573381 b w577920).symm)
  refine ⟨⟨v, w363338, huniq⟩, fun v₀ hv₀ => ?_⟩
  obtain rfl := huniq v₀ hv₀
  
  filter_upwards [Ioo_mem_nhdsGT w063300] with b hb
  have hK : ∀ x ∈ Icc (x₀ - ρ / 2) b, L x ∈ N := fun x hx => w821099 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hb.2, min_le_right c (x₀ + ρ / 2)])
  have w436714 : ∀ᶠ p in 𝓝 (u, h), ∀ x ∈ Icc (x₀ - ρ / 2) b, (p.1, (⟨x, p.2⟩ : ℂ)) ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x hx =>
      (((continuous_fst.comp continuous_fst).prodMk (w504868.comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))).tendsto ((u, h), x)).eventually
        (w194282.mem_nhds (hK x hx))
  
  have w751357 : ∀ t, w799124 u b t := (hI b hb).1
  have hw₁ : ∀ᶠ w in 𝓝 (u, z), ∀ x ∈ Icc (x₀ - ρ / 2) b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N :=
    (((continuous_fst.prodMk (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))).tendsto
      (u, z))).eventually w436714
  have hw₂ : ∀ᶠ w in 𝓝 (u, z), ∀ t, w799124 w.1 b t :=
    ((continuous_fst.prodMk continuous_const).tendsto (u, z)).eventually (S.line u b h w751357).2.2
  have hw₃ : ∀ᶠ w in 𝓝 (u, z), S.Y v (w.1, b, w.2.1.im) ∈ ball z.2 ε := by
    have hY : ContinuousAt (fun w : w209440 k d × ℂ × ℂ => S.Y v (w.1, b, w.2.1.im)) (u, z) :=
      ((S.line u b h w751357).2.1 v).comp (f := fun w : w209440 k d × ℂ × ℂ => (w.1, b, w.2.1.im)) (by fun_prop)
    refine hY.eventually (isOpen_ball.mem_nhds ?_)
    rw [mem_ball, dist_eq_norm]
    change ‖S.Y v (u, b, h) - z.2‖ < ε
    rw [w573381 b hb]; linarith [(w291740 _ (hI b hb).2).2.2.1]
  have hw₄ : ∀ᶠ w in 𝓝 (u, z), w.2.2 ∈ ball z.2 ε ∧ w.2.1.re ∈ Ioo (x₀ - ρ / 2) b := by
    have hc₂ : Continuous fun w : w209440 k d × ℂ × ℂ => (w.2.2, w.2.1.re) := by fun_prop
    have := (hc₂.tendsto (u, z)).eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (z.2, z.1.re) ∈ ball z.2 ε ×ˢ Ioo (x₀ - ρ / 2) b from ⟨mem_ball_self hε, by linarith, hb.1⟩))
    exact this
  filter_upwards [hw₁, hw₂, hw₃, hw₄] with w hwt hwr hwy ⟨w503105, hwl, hwb⟩ _ v' hv'
  
  have w537471 := (w038275 C.w972456 hk w.1 w.2.1.re).filter_mono
    (nhdsWithin_mono _ fun b hb => ne_of_gt hb)
  filter_upwards [w537471, Ioo_mem_nhdsGT hwb, hv'.eventually (isOpen_ball.mem_nhds w503105)] with b' w769713 w284649 w604454
  have w340144 : ∀ x ∈ Icc b' b, (w.1, (⟨x, w.2.1.im⟩ : ℂ)) ∈ N := fun x hx =>
    hwt x ⟨by linarith [hx.1, w284649.1, hwl], hx.2⟩
  have hadm : w668408 w.1 b' b w.2.1.im := ⟨w284649.2.le, fun t => ⟨w769713 t, hwr t⟩, fun x hx => (w291740 _ (w340144 x hx)).1⟩
  refine ⟨hadm, ?_⟩
  obtain ⟨η, w528013, w516342, w358774, w370142⟩ := S.cross w.1 b' b w.2.1.im v' hadm
  have key : ∀ x ∈ Icc b' b, ‖η x - z.2‖ < ε → η x = σ (w.1, ⟨x, w.2.1.im⟩) := fun x hx hd =>
    (w291740 _ (w340144 x hx)).2.2.2 _ (w516342 x hx) hd
  have w876286 : b' ∈ Icc b' b := ⟨le_rfl, w284649.2.le⟩
  have w917417 : b ∈ Icc b' b := ⟨w284649.2.le, le_rfl⟩
  have hstart : ‖η b' - z.2‖ < ε / 2 := by
    have hd : ‖η b' - z.2‖ < ε := by rw [w358774]; simpa [dist_eq_norm] using w604454
    rw [key b' w876286 hd]; exact (w291740 _ (w340144 b' w876286)).2.2.1
  have w890221 : ‖η b - z.2‖ < ε := by
    by_contra w713276
    push Not at w713276
    obtain ⟨x, hx, hxv⟩ := intermediate_value_Icc w284649.2.le ((w528013.sub continuousOn_const).norm)
      (show 3 * ε / 4 ∈ Icc ‖η b' - z.2‖ ‖η b - z.2‖ from ⟨by linarith, by linarith⟩)
    have w690176 : ‖η x - z.2‖ = 3 * ε / 4 := hxv
    have hxd : ‖η x - z.2‖ < ε := by linarith
    have h1 := (w291740 _ (w340144 x hx)).2.2.1
    rw [← key x hx hxd] at h1
    linarith
  have h1 : S.Y (S.M w.1 b' b w.2.1.im v') (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) := by
    rw [← w370142]; exact key b w917417 w890221
  have h2 : S.Y v (w.1, b, w.2.1.im) = σ (w.1, ⟨b, w.2.1.im⟩) :=
    (w291740 _ (w340144 b w917417)).2.2.2 _ (w541694 S _ hwr _) (by simpa [dist_eq_norm] using hwy)
  exact (S.line w.1 b w.2.1.im hwr).1.injOn (mem_univ _) (mem_univ _) (h1.trans h2.symm)

end w439130.w705092.w494574.w561867
