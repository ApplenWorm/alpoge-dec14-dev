import P.M28213

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w494574.w561867
open w823593 w057328

private lemma w585174 {d : ℕ} (b : Fin d → ℂ) (w295639 : (v730958 b).Monic)
    (w795580 : (v730958 b).natDegree = d) : ∃ y : Fin d → ℂ, v730958 b = ∏ i, (X - C (y i)) := by
  have hroots : Multiset.card (v730958 b).roots = (v730958 b).natDegree :=
    splits_iff_card_roots.1 (IsAlgClosed.splits _)
  have hlen : (v730958 b).roots.toList.length = d := by rw [Multiset.length_toList, hroots, w795580]
  refine ⟨fun i => (v730958 b).roots.toList.getD i 0, ?_⟩
  have key : ∀ (l : List ℂ) (n : ℕ), l.length = n →
      ∏ i : Fin n, (X - C (l.getD i 0)) = (l.map fun a => X - C a).prod := by
    intro l n h
    subst h
    rw [← Fin.prod_ofFn]
    congr 1
    apply List.ext_getElem <;> simp
  rw [key _ _ hlen]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq w295639 hroots,
    ← Multiset.coe_toList (v730958 b).roots]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma w494764 (n : ℕ) : IsOpen {y : Fin n → ℂ | Function.Injective y} := by
  have : {y : Fin n → ℂ | Function.Injective y} = ⋂ i, ⋂ j, {y | y i = y j → i = j} := by
    ext y
    simp [Function.Injective]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simpa [hij] using isOpen_ne_fun (continuous_apply i) (continuous_apply j)

private lemma w612799 (w130481 : w335791) (d : ℕ) :
    IsOpen {b : Fin d → ℂ | (v730958 b).Separable} := by
  refine isOpen_iff_mem_nhds.2 fun b hb => ?_
  obtain ⟨w295639, w795580, -, -, w752278⟩ := w130481 d b
  obtain ⟨y, hy⟩ := w585174 b w295639 w795580
  change (v730958 b).Separable at hb
  rw [hy, separable_prod_X_sub_C_iff] at hb
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (w494764 d) y hb
  filter_upwards [w752278 y hy δ hδ] with b' ⟨y', hy', w337904⟩
  rw [hy', separable_prod_X_sub_C_iff]
  exact hball (by rwa [mem_ball, dist_eq_norm])

private lemma w891924 {s : Set ℂ} (hs : s.Finite) (z : ℂ) :
    ∀ᶠ w in 𝓝[≠] z, w ∉ s := by
  have : ∀ᶠ w in 𝓝 z, w ∉ s \ {z} :=
    (hs.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with w h1 h2
  exact fun hw => h1 ⟨hw, h2⟩

private lemma w627818 {k d : ℕ} :
    Continuous fun w : w209440 k d × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [w209440.F, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_finsetSum, eval_mul]
  fun_prop

theorem w969899 : w358531 := by
  intro w265778 w570656 k d n Q A Ω v hR H x x' g hH hnorm hper w099264 hx0 w139471
  classical
  have hk : 0 < k := Q.pos
  have hcov : IsCoveringMap A.π := isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering
  let W : Set (ℝ × ℂ) := {p | (H p).w767388}
  let S : ℝ → Set ℂ := fun θ => {l | (θ, l) ∈ W}
  have w752278 : ∀ θ z, ∀ᶠ l in 𝓝[≠] z, l ∈ S θ := fun θ z => by
    filter_upwards [w891924 (w099264 θ).1 z] with l hl
    show (H (θ, l)).w767388
    simpa using hl
  have w432456 : ∀ p i, ((H p).1.F ((H p).2 i).1).IsRoot ((H p).2 i).2 := by
    rintro ⟨θ, z⟩ i
    have hc : Continuous fun l : ℂ => ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 :=
      w627818.comp ((continuous_fst.comp (hH.comp (Continuous.prodMk_right θ))).prodMk
        (((continuous_apply i).comp (continuous_snd.comp (hH.comp (Continuous.prodMk_right θ))))))
    have w005232 : IsClosed {l : ℂ | ((H (θ, l)).1.F ((H (θ, l)).2 i).1).eval ((H (θ, l)).2 i).2 = 0} :=
      isClosed_eq hc continuous_const
    have ht : Tendsto (fun l : ℂ => l) (𝓝[≠] z) (𝓝 z) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine w005232.mem_of_tendsto ht ?_
    filter_upwards [w752278 θ z] with l hl
    exact (hl.2.1 i).2.2
  have w692410 : IsOpen W := by
    have : W = {p | (v730958 (H p).1.2).Separable} ∩
        (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) ∩
        {p | Function.Injective fun i => ((H p).2 i).1} := by
      refine Set.ext fun p => ⟨fun ⟨⟨_, h1⟩, h2, h3⟩ => ⟨⟨h1, mem_iInter.2 fun i => (h2 i).2.1⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨(hnorm p).1, h1⟩, fun i => ⟨mem_univ _, mem_iInter.1 h2 i, w432456 p i⟩, h3⟩⟩
    rw [this]
    have hsep := (w265778.w972456 k (d + 2) hk).2.1
    have w009678 : Continuous fun p => (H p).1.2 := continuous_snd.comp (continuous_fst.comp hH)
    have hci : ∀ i, Continuous fun p => ((H p).2 i).1 := fun i =>
      continuous_fst.comp ((continuous_apply i).comp (continuous_snd.comp hH))
    have w802905 : IsOpen {p | (v730958 (H p).1.2).Separable} :=
      (w612799 w265778.w130481 (d + 2)).preimage w009678
    have w538570 : IsOpen (⋂ i, {p | ((H p).1.F ((H p).2 i).1).Separable}) :=
      isOpen_iInter_of_finite fun i =>
        hsep.preimage (f := fun p => ((H p).1, ((H p).2 i).1)) ((continuous_fst.comp hH).prodMk (hci i))
    have w179563 : IsOpen {p | Function.Injective fun i => ((H p).2 i).1} :=
      (w494764 n).preimage (f := fun p i => ((H p).2 i).1) (continuous_pi hci)
    exact (w802905.inter w538570).inter w179563
  obtain ⟨e, he, heH⟩ : ∃ e : ℝ → ℂ → w514595 k (d + 2) n, (∀ θ l (h : l ∈ S θ), e θ l = ⟨H (θ, l), h⟩) ∧
      ∀ θ θ' l, H (θ, l) = H (θ', l) → e θ l = e θ' l := by
    refine ⟨fun θ l => if h : (H (θ, l)).w767388 then ⟨H (θ, l), h⟩ else x 0, fun θ l h => ?_, fun θ θ' l h => ?_⟩
    · have h' : (H (θ, l)).w767388 := h
      simp [h']
    · simp only [h]
  have hS0 : ∀ θ, (0 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 0)).w767388
    rw [← (w099264 θ).2.1]
    exact (x θ).2
  have hS1 : ∀ θ, (1 : ℂ) ∈ S θ := fun θ => by
    show (H (θ, 1)).w767388
    rw [← (w099264 θ).2.2]
    exact (x' θ).2
  have hex : ∀ θ, e θ 0 = x θ := fun θ => by
    rw [he θ 0 (hS0 θ)]
    exact Subtype.ext (w099264 θ).2.1.symm
  have hex' : ∀ θ, e θ 1 = x' θ := fun θ => by
    rw [he θ 1 (hS1 θ)]
    exact Subtype.ext (w099264 θ).2.2.symm
  have w035815 : ∀ θ, IsPreconnected (S θ) := fun θ => by
    have : S θ = {l | ¬(H (θ, l)).w767388}ᶜ := by
      ext l
      simp [S, W]
    rw [this]
    exact ((w099264 θ).1.countable.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have w706962 : ContinuousOn (fun p : ℝ × ℂ => e p.1 p.2) W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : W.domRestrict (fun p : ℝ × ℂ => e p.1 p.2) = fun p => ⟨H p.1, p.2⟩ := by
      funext p
      exact he p.1.1 p.1.2 p.2
    rw [this]
    exact (hH.comp continuous_subtype_val).subtype_mk _
  have w944894 : ∀ θ, ContinuousOn (e θ) (S θ) := fun θ =>
    w706962.comp (Continuous.prodMk_right θ).continuousOn
      (fun _ hl => hl : MapsTo (fun l : ℂ => (θ, l)) (S θ) W)
  have hxc : Continuous x := continuous_induced_rng.2 <| by
    have : Subtype.val ∘ x = fun θ => H (θ, 0) := funext fun θ => (w099264 θ).2.1
    rw [this]
    exact hH.comp (Continuous.prodMk_left 0)
  have w976298 : IsClopen Ω := hR.1
  have w535796 : ∀ θ, x θ ∈ Ω := fun θ =>
    (isPreconnected_range hxc).subset_isClopen w976298 ⟨x 0, mem_range_self 0, hx0⟩ (mem_range_self θ)
  have w382228 : ∀ θ, ∀ l ∈ S θ, e θ l ∈ Ω := fun θ l hl =>
    ((w035815 θ).image _ (w944894 θ)).subset_isClopen w976298
      ⟨e θ 0, mem_image_of_mem _ (hS0 θ), by rw [hex θ]; exact w535796 θ⟩ (mem_image_of_mem _ hl)
  have w645889 : ∀ θ, ∀ z ∈ univ \ S θ, w218170 A.G A.π (fun s => e θ (z + s)) (· = 1) := by
    intro θ z _
    obtain ⟨O, hO, hloc⟩ := w570656 k d n Q A Ω v hR (H (θ, z)) (hnorm _)
    have h1 : ∀ᶠ l in 𝓝 z, H (θ, l) ∈ O :=
      (hH.comp (Continuous.prodMk_right θ)).continuousAt.preimage_mem_nhds hO
    obtain ⟨ε₁, hε₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨ε₂, hε₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (w752278 θ z))
    unfold w218170
    filter_upwards [Ioo_mem_nhdsGT (lt_min hε₁ hε₂)] with r hr γ w056674 w006247 g' hg'
    have hdist : ∀ φ : ℝ, dist (z + circleMap 0 r φ) z = r := fun φ => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_circleMap_zero, abs_of_pos hr.1]
    have hmem : ∀ φ : ℝ, z + circleMap 0 r φ ∈ S θ := fun φ => by
      refine hb₂ ((hdist φ).trans_lt (hr.2.trans_le (min_le_right _ _))) ?_
      intro h
      have := hdist φ
      rw [h, dist_self] at this
      exact hr.1.ne this
    have w996984 : Continuous fun φ => e θ (z + circleMap 0 r φ) :=
      (w944894 θ).comp_continuous (continuous_const.add (continuous_circleMap 0 r)) hmem
    have hl : v296056 A (fun φ => e θ (z + circleMap 0 r φ)) g' :=
      ((w265778.w081456 _ A g').1 _ w996984).1 γ w056674 w006247 hg'
    refine hloc _ g' (w382228 θ _ (hmem 0)) (fun φ => ?_) hl
    show (e θ (z + circleMap 0 r φ)).1 ∈ O
    rw [he θ _ (hmem φ)]
    exact hb₁ ((hdist φ).trans_lt (hr.2.trans_le (min_le_left _ _)))
  obtain ⟨γ, w056674, w006247, w167722⟩ := w139471
  have hlift : ∀ θ, ∃ τ : ℂ → A.Z, ContinuousOn τ (S θ) ∧ τ 0 = γ θ ∧ ∀ s, A.π (τ s) = e θ s := by
    intro θ
    obtain ⟨-, hl⟩ := w265778.w549930 (w514595 k (d + 2) n) A.Z A.G A.π (e θ) univ (S θ) A.principal
      isOpen_univ convex_univ (subset_univ _) (fun z _ => w752278 θ z) (w944894 θ) (w645889 θ)
    exact hl 0 (γ θ) (by rw [w006247, hex])
  choose τ w242877 w551961 w447500 using hlift
  have w887369 : Continuous fun θ => τ θ 1 :=
    w265778.w138934 ℝ (w514595 k (d + 2) n) A.Z A.π W (fun p => τ p.1 p.2) hcov w692410
      (w706962.congr fun p _ => w447500 p.1 p.2) (fun θ => ⟨hS0 θ, hS1 θ, w035815 θ, w242877 θ⟩)
      (by convert w056674 using 1; funext θ; exact w551961 θ)
  have w522053 : S (2 * Real.pi) = S 0 := by
    ext l
    show (H _).w767388 ↔ (H _).w767388
    rw [hper]
  have w425558 : e (2 * Real.pi) = e 0 := funext fun l => heH _ _ l (hper l)
  have huniq : τ (2 * Real.pi) 1 = g • τ 0 1 := by
    have : PreconnectedSpace (S 0) := isPreconnected_iff_preconnectedSpace.1 (w035815 0)
    have h1 : Continuous fun w : S 0 => τ (2 * Real.pi) w := by
      have := w242877 (2 * Real.pi)
      rw [w522053] at this
      exact continuousOn_iff_continuous_domRestrict.1 this
    have h2 : Continuous fun w : S 0 => g • τ 0 w :=
      (A.principal.cont g).comp (continuousOn_iff_continuous_domRestrict.1 (w242877 0))
    have := hcov.eq_of_comp_eq h1 h2
      (funext fun w => by
        show A.π (τ (2 * Real.pi) w) = A.π (g • τ 0 w)
        rw [w447500, A.principal.inv, w447500, w425558])
      ⟨0, hS0 0⟩ (by
        show τ (2 * Real.pi) 0 = g • τ 0 0
        rw [w551961, w551961, w167722])
    exact congrFun this ⟨1, hS1 0⟩
  refine ⟨by rw [← hex' 0]; exact w382228 0 1 (hS1 0), ?_⟩
  unfold v296056
  exact ⟨fun θ => τ θ 1, w887369, fun θ => by rw [w447500, hex'], huniq⟩

end w439130.w705092.w494574.w561867
