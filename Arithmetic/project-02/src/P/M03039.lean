import P.M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w439130.w705092.w823593

private theorem w062582 {ι : Type} [Fintype ι] (S : Set (ℂ × ℂ)) (D : ι → Set ℂ)
    (g : ι → ℂ → ℂ × ℂ) (hD : ∀ i, IsConnected (D i)) (hg : ∀ i, ContinuousOn (g i) (D i))
    (hmaps : ∀ i, MapsTo (g i) (D i) S) (hsurj : ∀ z ∈ S, ∃ i, z ∈ g i '' D i)
    (hdisj : ∀ i j, ∀ z ∈ g i '' D i, z ∈ g j '' D j → i = j)
    (hopen : ∀ i, ∀ z ∈ g i '' D i, ∃ M ∈ 𝓝 z, S ∩ M ⊆ g i '' D i) :
    Nat.card (ConnectedComponents S) = Fintype.card ι := by
  classical
  set A : ι → Set S := fun i => Subtype.val ⁻¹' (g i '' D i) with hA
  have w252994 : ∀ i, Subtype.val '' A i = g i '' D i := fun i => by
    rw [hA, Subtype.image_preimage_coe]
    exact inter_eq_right.2 ((hmaps i).image_subset)
  have w022644 : ∀ i, IsPreconnected (A i) := fun i => by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, w252994]
    exact (hD i).isPreconnected.image _ (hg i)
  have hAopen : ∀ i, IsOpen (A i) := fun i => by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨M, hM, w247499⟩ := hopen i z hz
    rw [mem_nhds_subtype]
    exact ⟨M, hM, fun w hw => w247499 ⟨w.2, hw⟩⟩
  have hcover : ∀ z : S, ∃ i, z ∈ A i := fun z => hsurj z z.2
  have w838422 : ∀ i, IsClosed (A i) := fun i => by
    have hcompl : (A i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), A j := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_singleton_iff, exists_prop]
      constructor
      · intro hz
        obtain ⟨j, hj⟩ := hcover z
        exact ⟨j, fun h => hz (h ▸ hj), hj⟩
      · rintro ⟨j, hji, hj⟩ hz
        exact hji (hdisj j i z hj hz)
    rw [← isOpen_compl_iff, hcompl]
    exact isOpen_biUnion fun j _ => hAopen j
  have w713276 : ∀ i, (A i).Nonempty := fun i => by
    obtain ⟨s, hs⟩ := (hD i).nonempty
    exact ⟨⟨g i s, hmaps i hs⟩, mem_image_of_mem _ hs⟩
  choose a ha using w713276
  let φ : ι → ConnectedComponents S := fun i => ConnectedComponents.mk (a i)
  have hbij : Function.Bijective φ := by
    constructor
    · intro i j hij
      have hcc := ConnectedComponents.coe_eq_coe.1 hij
      have h1 : a j ∈ connectedComponent (a i) := hcc ▸ mem_connectedComponent
      exact hdisj i j _ ((IsClopen.connectedComponent_subset ⟨w838422 i, hAopen i⟩ (ha i)) h1) (ha j)
    · intro c
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      obtain ⟨i, hi⟩ := hcover z
      exact ⟨i, ConnectedComponents.coe_eq_coe.2
        (connectedComponent_eq ((w022644 i).subset_connectedComponent (ha i) hi))⟩
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), Nat.card_eq_fintype_card]

private theorem w514639 (hP : w734492) {k d : ℕ} (hk : 0 < k) (u : w209440 k d) {z : ℂ × ℂ}
    (hsep : (u.F z.1).Separable) (w432456 : (u.F z.1).IsRoot z.2) :
    ∃ M ∈ 𝓝 z, ∀ w ∈ M, ∀ w' ∈ M, w.1 = w'.1 → (u.F w.1).IsRoot w.2 → (u.F w'.1).IsRoot w'.2 → w = w' := by
  obtain ⟨hcov, -, -⟩ := hP k d hk
  let E := {z : (w209440 k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2}
  let z0 : E := ⟨((u, z.1), z.2), w432456⟩
  obtain ⟨e, he, hfe⟩ := hcov.isLocalHomeomorphOn z0 hsep
  obtain ⟨V, hV, w790689⟩ := isOpen_induced_iff.1 e.open_source
  let ι : ℂ × ℂ → (w209440 k d × ℂ) × ℂ := fun w => ((u, w.1), w.2)
  have hι : Continuous ι := by fun_prop
  have w333658 : ι z ∈ V := by
    have : z0 ∈ Subtype.val ⁻¹' V := w790689 ▸ he
    exact this
  refine ⟨ι ⁻¹' V, hι.continuousAt.preimage_mem_nhds (hV.mem_nhds w333658), ?_⟩
  intro w hw w' hw' h1 hr hr'
  have hw0 : (⟨ι w, hr⟩ : E) ∈ e.source := by rw [← w790689]; exact hw
  have w492100 : (⟨ι w', hr'⟩ : E) ∈ e.source := by rw [← w790689]; exact hw'
  have heq := e.injOn hw0 w492100 (by rw [← hfe]; simp [ι, h1])
  exact Prod.ext h1 (congrArg (fun x : E => x.1.2) heq)

private theorem w903966 {e : ℕ} {ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) : IsConnected (w940834 e ρ) := by
  have w181343 : w940834 e ρ = Complex.exp '' {z : ℂ | z.re < Real.log ρ / e} := by
    ext s
    constructor
    · rintro ⟨hs, w054901⟩
      refine ⟨Complex.log s, ?_, Complex.exp_log hs⟩
      have hpos : 0 < ‖s‖ := norm_pos_iff.2 hs
      show (Complex.log s).re < _
      rw [Complex.log_re]
      rw [lt_div_iff₀ (by exact_mod_cast he), mul_comm, ← Real.log_pow]
      exact Real.log_lt_log (pow_pos hpos e) w054901
    · rintro ⟨z, hz, rfl⟩
      refine ⟨Complex.exp_ne_zero z, ?_⟩
      rw [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.lt_log_iff_exp_lt hρ]
      have := (lt_div_iff₀ (by exact_mod_cast he : (0 : ℝ) < e)).1 hz
      linarith
  rw [w181343]
  exact ((convex_halfSpace_re_lt _).isConnected ⟨((Real.log ρ / e - 1 : ℝ) : ℂ), by simp⟩).image _
    Complex.continuous_exp.continuousOn

private theorem w236005 (e : ℕ) (ρ : ℝ) : IsOpen (w940834 e ρ) := by
  show IsOpen ({s : ℂ | s ≠ 0} ∩ {s : ℂ | ‖s‖ ^ e < ρ})
  exact isOpen_ne.inter (isOpen_lt (by fun_prop) continuous_const)

private theorem w523665 (b : ℂ) {e : ℕ} {s : ℂ} (he : 0 < e) (hs : s ≠ 0) :
    𝓝 (b + s ^ e) ≤ map (fun t => b + t ^ e) (𝓝 s) := by
  have h := (hasStrictDerivAt_pow e s).const_add b
  exact (h.map_nhds_eq (mul_ne_zero (Nat.cast_ne_zero.2 he.ne') (pow_ne_zero _ hs))).ge

private theorem w771120 (b : ℂ) {e : ℕ} {ρ : ℝ} {s : ℂ} (hs : s ∈ w940834 e ρ) : b + s ^ e ∈ ball b ρ \ {b} := by
  refine ⟨?_, fun h => pow_ne_zero e hs.1 ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_pow]
    exact hs.2
  · simpa using h

private theorem w993026 (hP : w734492) {k d : ℕ} (hk : 0 < k) (u : w209440 k d) (b : ℂ) {ρ : ℝ}
    {ι : Type} [Fintype ι] (e : ι → ℕ) (Y : ι → ℂ → ℂ) (he : ∀ i, 0 < e i) (hρ : 0 < ρ)
    (hsep : ∀ T ∈ ball b ρ \ {b}, (u.F T).Separable) (hY : ∀ i, ContinuousOn (Y i) (w940834 (e i) ρ))
    (w432456 : ∀ i, ∀ s ∈ w940834 (e i) ρ, (u.F (b + s ^ e i)).IsRoot (Y i s))
    (hsurj : ∀ T ∈ ball b ρ \ {b}, ∀ y, (u.F T).IsRoot y →
      ∃ i, ∃ s ∈ w940834 (e i) ρ, b + s ^ e i = T ∧ Y i s = y)
    (hinj : ∀ i j, ∀ s ∈ w940834 (e i) ρ, ∀ t ∈ w940834 (e j) ρ, b + s ^ e i = b + t ^ e j → Y i s = Y j t →
      i = j) :
    Nat.card (ConnectedComponents (u.w482450 (ball b ρ \ {b}))) = Fintype.card ι := by
  have hT : ∀ i, ∀ s ∈ w940834 (e i) ρ, b + s ^ e i ∈ ball b ρ \ {b} := fun i s hs => w771120 b hs
  let g : ι → ℂ → ℂ × ℂ := fun i s => (b + s ^ e i, Y i s)
  have hmaps : ∀ i, MapsTo (g i) (w940834 (e i) ρ) (u.w482450 (ball b ρ \ {b})) := fun i s hs =>
    ⟨hT i s hs, hsep _ (hT i s hs), w432456 i s hs⟩
  refine w062582 _ (fun i => w940834 (e i) ρ) g
    (fun i => w903966 (he i) hρ)
    (fun i => (continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)) hmaps ?_ ?_ ?_
  · rintro ⟨T, y⟩ ⟨w789912, -, hy⟩
    obtain ⟨i, s, hs, rfl, rfl⟩ := hsurj T w789912 y hy
    exact ⟨i, s, hs, rfl⟩
  · rintro i j z ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
    exact (hinj j i t ht s hs (congrArg Prod.fst hst) (congrArg Prod.snd hst)).symm
  · rintro i z ⟨s, hs, rfl⟩
    obtain ⟨-, w057644, w024112⟩ := hmaps i hs
    obtain ⟨M0, w646646, w218421⟩ := w514639 hP hk u w057644 w024112
    have w783857 : ContinuousAt (g i) s :=
      ((continuousOn_const.add (continuous_pow _).continuousOn).prodMk (hY i)).continuousAt
        ((w236005 _ _).mem_nhds hs)
    have hW : w940834 (e i) ρ ∩ g i ⁻¹' M0 ∈ 𝓝 s :=
      inter_mem ((w236005 _ _).mem_nhds hs) (w783857.preimage_mem_nhds w646646)
    have w514009 : (fun t => b + t ^ e i) '' (w940834 (e i) ρ ∩ g i ⁻¹' M0) ∈ 𝓝 (b + s ^ e i) :=
      w523665 b (he i) hs.1 (image_mem_map hW)
    refine ⟨M0 ∩ Prod.fst ⁻¹' ((fun t => b + t ^ e i) '' (w940834 (e i) ρ ∩ g i ⁻¹' M0)),
      inter_mem w646646 (continuous_fst.continuousAt.preimage_mem_nhds w514009), ?_⟩
    rintro w ⟨⟨-, -, hw⟩, w777156, ⟨t, ⟨ht, w266924⟩, hwt⟩⟩
    refine ⟨t, ht, (w218421 _ w266924 w w777156 hwt (hmaps i ht).2.2 hw)⟩

theorem w774557 : w008074 := by
  intro hL hP k d u X _ C f l β e σ r hk hC hE hf hbij b
  have hr : 0 < r := hE.1
  obtain ⟨hmonic, hfin, -, -, -⟩ := (hP k d hk).2.2 u
  have w423081 : ∀ x T, x ∈ C.Ω → C.p x 0 = T → x ∈ C.v288850 (fun _ => T) := fun x T hx hT =>
    ⟨hx, funext fun j => by rw [Fin.fin_one_eq_zero j]; exact hT⟩
  have w553777 : ∀ T y, (u.F T).IsRoot y ↔ y ∈ (u.F T).rootSet ℂ := fun T y => by
    simp [mem_rootSet, (hmonic T).1.ne_zero, IsRoot.def]
  have w373821 : ({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.v288850 fun _ => T) ((u.F T).rootSet ℂ)}).Finite :=
    hfin.union (Filter.eventually_cofinite.1 hbij)
  have w512847 : ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r).Subsingleton := by
    rintro c ⟨hc, hcb⟩ c' ⟨hc', w266330⟩
    by_contra w713276
    have h2 := (hE.2.1 c hc).2 c' hc' (fun h => w713276 h.symm)
    rw [mem_ball, dist_eq_norm] at hcb w266330
    have h3 : ‖c' - c‖ ≤ ‖c' - b‖ + ‖c - b‖ := by
      rw [show c' - c = (c' - b) - (c - b) by ring]
      exact norm_sub_le _ _
    linarith
  set K := (({T | ¬(u.F T).Separable} ∪ {T | ¬BijOn f (C.v288850 fun _ => T) ((u.F T).rootSet ℂ)}) ∪
    ({c | MvPolynomial.eval (fun _ => c) C.Δ = 0} ∩ ball b r)) \ {b}
  have hKf : K.Finite := Set.Finite.subset (w373821.union w512847.finite) sdiff_subset
  obtain ⟨ε, hε, w019283⟩ := Metric.isOpen_iff.1 hKf.isClosed.isOpen_compl b (fun h => h.2 rfl)
  have w083854 : 0 < min ε r := lt_min hε hr
  have w926297 : ∀ T ∈ ball b (min ε r) \ {b}, (u.F T).Separable ∧
      BijOn f (C.v288850 fun _ => T) ((u.F T).rootSet ℂ) ∧ MvPolynomial.eval (fun _ => T) C.Δ ≠ 0 := by
    rintro T ⟨w789912, w172530⟩
    have hTK : T ∉ K := w019283 (ball_subset_ball (min_le_left _ _) w789912)
    have w351038 : T ∈ ball b r := ball_subset_ball (min_le_right _ _) w789912
    refine ⟨?_, ?_, ?_⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inl h), w172530⟩
    · by_contra h
      exact hTK ⟨Or.inl (Or.inr h), w172530⟩
    · intro h
      exact hTK ⟨Or.inr ⟨h, w351038⟩, w172530⟩
  unfold w209440.w744116
  split_ifs with hb
  · filter_upwards [Ioo_mem_nhdsGT w083854] with r' hr'
    have w133544 : r' < r := lt_of_lt_of_le hr'.2 (min_le_right _ _)
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have hdisc : ∀ i : Fin l, w940834 (e i) r' ⊆ w940834 (e i) r := fun i s hs => ⟨hs.1, hs.2.trans w133544⟩
    have w890221 : ∀ i : Fin l, β i = some b → ∀ s ∈ w940834 (e i) r,
        σ i s ∈ C.Ω ∧ C.p (σ i s) 0 = b + s ^ e i := fun i hi s hs => by
      have h := (hE.2.2.1 i).2.2.2 s hs
      rw [hi] at h
      exact h
    rw [← Fintype.card_subtype]
    refine w993026 hP hk u b (ι := {i // β i = some b}) (fun i => e i.1)
      (fun i s => f (σ i.1 s)) (fun i => (hE.2.2.1 i.1).1) hr'.1 (fun T hT => (w926297 T (hsub T hT)).1)
      ?_ ?_ ?_ ?_
    · intro i
      exact hf.comp ((hE.2.2.1 i.1).2.2.1.mono (hdisc i.1))
        (fun s hs => ((hE.2.2.1 i.1).2.2.2 s (hdisc i.1 hs)).1)
    · rintro ⟨i, hi⟩ s hs
      obtain ⟨hx, hpx⟩ := w890221 i hi s (hdisc i hs)
      exact (w553777 _ _).2 ((w926297 _ (hsub _ (w771120 b hs))).2.1.mapsTo (w423081 _ _ hx hpx))
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (w926297 T (hsub T hT)).2.1.surjOn ((w553777 _ _).1 hy)
      have hpx : C.p x 0 = T := by rw [show C.p x = fun _ => T from hx.2]
      have w351038 : ‖T - b‖ < r := by rw [← dist_eq_norm]; exact lt_trans hT.1 w133544
      obtain ⟨⟨i, s⟩, ⟨hs, hσ⟩, -⟩ := hE.2.2.2 x hx.1 (Or.inr ⟨b, hb, by rw [hpx]; exact w351038⟩)
      have hpi := ((hE.2.2.1 i).2.2.2 s hs).2
      rw [hσ, hpx] at hpi
      have hβ : β i = some b := by
        cases w521748 : β i with
        | none =>
          exfalso
          rw [w521748] at hpi
          simp only [w946858, Option.elim] at hpi
          have hsn : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.2 hs.1) _
          have h1 : r⁻¹ < ‖T‖ := by
            rw [hpi, norm_inv, norm_pow]
            exact (inv_lt_inv₀ hr hsn).2 hs.2
          have h2 := (hE.2.1 b hb).1
          have h3 : ‖T‖ ≤ ‖b‖ + ‖T - b‖ := by
            calc ‖T‖ = ‖b + (T - b)‖ := by rw [add_sub_cancel]
              _ ≤ _ := norm_add_le _ _
          linarith
        | some b' =>
          by_contra w713276
          have w475830 : b' ≠ b := fun h => w713276 (h ▸ rfl)
          have h2 := (hE.2.1 b hb).2 b' ((hE.2.2.1 i).2.1 b' w521748) w475830
          rw [w521748] at hpi
          simp only [w946858, Option.elim] at hpi
          have h3 : ‖T - b'‖ < r := by
            rw [hpi, add_sub_cancel_left, norm_pow]
            exact hs.2
          have h4 : ‖b' - b‖ ≤ ‖T - b‖ + ‖T - b'‖ := by
            rw [show b' - b = (T - b) - (T - b') by ring]
            exact norm_sub_le _ _
          linarith
      rw [hβ] at hpi
      simp only [w946858, Option.elim] at hpi
      refine ⟨⟨i, hβ⟩, s, ⟨hs.1, ?_⟩, hpi.symm, by simp [hσ]⟩
      have h := hT.1
      rw [mem_ball, dist_eq_norm, hpi, add_sub_cancel_left, norm_pow] at h
      exact h
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ s hs t ht hst w512742
      obtain ⟨hx, hpx⟩ := w890221 i hi s (hdisc i hs)
      obtain ⟨hx', w031730⟩ := w890221 j hj t (hdisc j ht)
      have hT := w771120 b hs
      have hxx := (w926297 _ (hsub _ hT)).2.1.injOn (w423081 _ _ hx hpx) (w423081 _ _ hx' (w031730.trans hst.symm)) w512742
      have w351038 : ‖C.p (σ i s) 0 - b‖ < r := by
        rw [hpx, add_sub_cancel_left, norm_pow]
        exact hs.2.trans w133544
      obtain ⟨z, -, huniq⟩ := hE.2.2.2 (σ i s) hx (Or.inr ⟨b, hb, w351038⟩)
      have h1 := huniq (i, s) ⟨hdisc i hs, rfl⟩
      have h2 := huniq (j, t) ⟨hdisc j ht, hxx.symm⟩
      exact Subtype.ext (congrArg Prod.fst (h2.trans h1.symm)).symm
  · obtain ⟨-, -, w345188, -⟩ := hL.w793227 1 X C hC
    set O : Set (Fin 1 → ℂ) := (fun ξ => ξ 0) ⁻¹' ball b (min ε r)
    have w420667 : IsOpen O := isOpen_ball.preimage (continuous_apply 0)
    have w803970 : Convex ℝ O := (convex_ball b (min ε r)).is_linear_preimage
      (f := fun ξ : Fin 1 → ℂ => ξ 0) ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have w488713 : ∀ ξ ∈ O, MvPolynomial.eval ξ C.Δ ≠ 0 := by
      intro ξ hξ
      rw [show ξ = fun _ => ξ 0 from funext fun j => by rw [Fin.fin_one_eq_zero j]]
      by_cases h : ξ 0 = b
      · rw [h]
        exact hb
      · exact (w926297 _ ⟨hξ, h⟩).2.2
    obtain ⟨τ, hτ, w751810⟩ := w345188 O w420667 w803970 w488713
    have w404670 : b + ((min ε r / 2 : ℝ) : ℂ) ∈ ball b (min ε r) \ {b} := by
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      · rw [mem_singleton_iff, add_eq_left, Complex.ofReal_eq_zero] at h
        linarith
    have w795580 : C.v957260 = k := by
      have hcomp := (w926297 _ w404670).2.1.comp (w751810 _ (show (fun _ : Fin 1 => _) ∈ O from w404670.1))
      have h := Nat.card_congr (Set.BijOn.equiv _ hcomp)
      rw [Nat.card_univ, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_eq_fintype_card] at h
      rw [h, card_rootSet_eq_natDegree (w926297 _ w404670).1 (IsAlgClosed.splits _), (hmonic _).2]
    filter_upwards [Ioo_mem_nhdsGT w083854] with r' hr'
    have hsub : ∀ T ∈ ball b r' \ {b}, T ∈ ball b (min ε r) \ {b} := fun T hT =>
      ⟨ball_subset_ball hr'.2.le hT.1, hT.2⟩
    have w509855 : ∀ s ∈ w940834 1 r', (fun _ : Fin 1 => b + s ^ 1) ∈ O := fun s hs =>
      (hsub _ (w771120 b hs)).1
    refine (w993026 hP hk u b (fun _ => 1) (fun i s => f (τ i fun _ => b + s ^ 1))
      (fun _ => one_pos) hr'.1 (fun T hT => (w926297 T (hsub T hT)).1) ?_ ?_ ?_ ?_).trans
      (by rw [Fintype.card_fin, w795580])
    · intro i
      exact hf.comp ((hτ i).2.1.comp (by fun_prop : Continuous fun s : ℂ => fun _ : Fin 1 => b + s ^ 1).continuousOn
        w509855) (fun s hs => ((hτ i).2.2 _ (w509855 s hs)).1)
    · intro i s hs
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ (w509855 s hs)
      exact (w553777 _ _).2 ((w926297 _ (hsub _ (w771120 b hs))).2.1.mapsTo ⟨hx, hpx⟩)
    · intro T hT y hy
      obtain ⟨x, hx, rfl⟩ := (w926297 T (hsub T hT)).2.1.surjOn ((w553777 _ _).1 hy)
      obtain ⟨i, -, rfl⟩ := (w751810 _ (show (fun _ : Fin 1 => T) ∈ O from (hsub T hT).1)).surjOn hx
      have hs : T - b ∈ w940834 1 r' := ⟨sub_ne_zero.2 hT.2, by rw [pow_one, ← dist_eq_norm]; exact hT.1⟩
      refine ⟨i, T - b, hs, by ring, ?_⟩
      show f (τ i fun _ => b + (T - b) ^ 1) = f (τ i fun _ => T)
      rw [pow_one, add_sub_cancel]
    · intro i j s hs t ht hst w512742
      have hξ := w509855 s hs
      have w082701 : (fun _ : Fin 1 => b + t ^ 1) = fun _ => b + s ^ 1 := funext fun _ => hst.symm
      change f (τ i fun _ => b + s ^ 1) = f (τ j fun _ => b + t ^ 1) at w512742
      rw [w082701] at w512742
      obtain ⟨hx, hpx⟩ := (hτ i).2.2 _ hξ
      obtain ⟨hx', w031730⟩ := (hτ j).2.2 _ hξ
      have hxx := (w926297 _ (hsub _ (w771120 b hs))).2.1.injOn ⟨hx, hpx⟩ ⟨hx', w031730⟩ w512742
      exact (w751810 _ hξ).injOn (mem_univ i) (mem_univ j) hxx

end w439130.w705092.w823593
