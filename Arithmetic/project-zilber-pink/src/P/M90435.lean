import P.M17130
import P.M10022

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.I
open Filter Topology Complex Asymptotics Function
open w810138.w468798 (v017302)
variable {d : Type} {r : ℝ} {y : d → ℂ} {f f' : ℂ → ℂ}

theorem w755986 : IsOpen v017302 := isOpen_lt continuous_const continuous_im
theorem w448661 : IsPreconnected v017302 := (convex_halfSpace_im_gt 0).isPreconnected
theorem w995766 : ∀ᶠ u in comap im atTop, u ∈ v017302 := tendsto_comap.eventually (eventually_gt_atTop 0)

theorem w009745 {R σ : Type} [CommRing R] [Algebra R ℂ] (c : MvPolynomial σ R) :
    Continuous fun t : σ → ℂ => MvPolynomial.aeval t c := by
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact MvPolynomial.continuous_eval _

theorem w278090 (h : AnalyticOnNhd ℂ f v017302) (h0 : ∀ᶠ u in comap im atTop, f u = 0) : ∀ u ∈ v017302, f u = 0 := by
  obtain ⟨A, hA⟩ := eventually_atTop.1 (eventually_comap.1 (h0.and w995766))
  exact h.eqOn_zero_of_preconnected_of_eventuallyEq_zero w448661 (z₀ := ⟨0, A + 1⟩)
    (hA _ (le_add_of_nonneg_right zero_le_one) _ rfl).2 (mem_of_superset
      ((isOpen_lt continuous_const continuous_im).mem_nhds (lt_add_one A)) fun u hu => (hA _ (le_of_lt hu) u rfl).1)

theorem v348260 (h : w849500 r y f) : ∃ e : ℕ, 0 < e ∧ ∀ u ∈ v017302, f (u + e) = f u := by
  classical
  obtain ⟨w464246, P, hP, h⟩ := h
  have sh : ∀ (k : ℝ), ∀ u ∈ v017302, u + k ∈ v017302 := fun k u hu => by simpa [v017302] using hu
  have a2 : ∀ k : ℕ, AnalyticOnNhd ℂ (fun u => f (u + k)) v017302 := fun k u hu =>
    (w464246 _ (sh k u hu)).comp_of_eq (analyticAt_id.add analyticAt_const) rfl
  have hI : I ∈ v017302 := by simp [v017302]
  by_contra H
  obtain ⟨u, h1, hu⟩ := (((Finset.range (P.natDegree + 1)).eventually_all (l := 𝓝[≠] I)).2 (fun j _ =>
    ((Finset.range j).eventually_all (p := fun (i : ℕ) u => ¬ f (u + j) = f (u + i))).2 fun i hi =>
      not_frequently.1 fun fr => H (by
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
        refine ⟨e + 1, e.succ_pos, fun u hu => ?_⟩
        convert (a2 _).eqOn_of_preconnected_of_frequently_eq (a2 i) w448661 hI fr (sh (-i) u hu) using 2
        all_goals push_cast; ring)) |>.and (nhdsWithin_le_nhds (w755986.mem_nhds hI))).exists
  have := (Finset.card_le_card_of_injOn (s := Finset.range (P.natDegree + 1)) (fun k : ℕ => f (u + k))
    (t := (P.map (MvPolynomial.aeval (w617739 r y u) : _ →ₐ[ℚ] ℂ).toRingHom).roots.toFinset) (fun k _ =>
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hP.map _).ne_zero).2 (by
        rw [Polynomial.IsRoot, Polynomial.eval_map, ← h _ (sh k u hu), show w617739 r y (u + ((k : ℝ) : ℂ)) =
          w617739 r y u by
            unfold w617739 ex
            rw [mul_add, exp_add, mul_comm _ ((k : ℝ) : ℂ), ofReal_natCast, exp_nat_mul_two_pi_mul_I, mul_one]]
        rfl))) fun i hi j hj e => by_contra fun h => (lt_or_gt_of_ne h).elim
      (fun h => h1 j hj i (Finset.mem_range.2 h) e.symm) fun h => h1 i hi j (Finset.mem_range.2 h) e).trans
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans Polynomial.natDegree_map_le))
  simp at this

theorem w899953 : Tendsto (w617739 r y) (comap im atTop) (𝓝 fun i => i.elim 0 y) :=
  tendsto_pi_nhds.2 fun i => i.rec (by
    simpa [Periodic.qParam, w617739, ex] using
      ((Periodic.qParam_tendsto one_pos).mono_right nhdsWithin_le_nhds).const_mul (r : ℂ))
    fun _ => tendsto_const_nhds

theorem v832321 (h : w849500 r y f) : ∃ C, ∀ᶠ u in comap im atTop, ‖f u‖₊ ≤ C := by
  obtain ⟨-, P, hP, h⟩ := h
  choose C hC using fun k => (((w009745 (P.coeff k)).tendsto _).comp
    (w899953 (r := r) (y := y))).nnnorm.isBoundedUnder_le
  refine ⟨(Finset.range P.natDegree).sup C + 1, ?_⟩
  filter_upwards [w995766, (Finset.range P.natDegree).eventually_all.2 fun k _ => eventually_map.1 (hC k)]
    with u hu hc
  refine (Polynomial.IsRoot.norm_lt_cauchyBound (hP.map _).ne_zero
    ((Polynomial.eval_map _ _).trans (h u hu))).le.trans ?_
  rw [Polynomial.cauchyBound, (hP.map _).leadingCoeff, nnnorm_one, div_one, hP.natDegree_map]
  exact add_le_add (Finset.sup_mono_fun fun k hk => by rw [Polynomial.coeff_map]; exact hc k hk) le_rfl

theorem w374419 : w840114 := fun d _ r y f h ⟨u₁, h1, h2⟩ => by
  obtain ⟨e, he, p⟩ := v348260 h
  obtain ⟨C, hC⟩ := v832321 h
  have e0 : (0 : ℝ) < e := Nat.cast_pos.2 he
  have w459039 : Periodic (v017302.indicator f) (e : ℝ) := fun u => by
    have : u + ((e : ℝ) : ℂ) ∈ v017302 ↔ u ∈ v017302 := by simp [v017302]
    by_cases hu : u ∈ v017302
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (this.2 hu), ofReal_natCast, p u hu]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (this.not.2 hu)]
  have w367924 : ∀ᶠ u in comap im atTop, DifferentiableAt ℂ (v017302.indicator f) u := w995766.mono fun u hu =>
    (h.1 u hu).differentiableAt.congr_of_eventuallyEq (mem_of_superset (w755986.mem_nhds hu)
      fun v w573381 => Set.indicator_of_mem w573381 f)
  have w931733 : ∀ᶠ u in comap im atTop, Periodic.cuspFunction e (v017302.indicator f) (Periodic.qParam e u) = f u :=
    w995766.mono fun u hu => (w459039.eq_cuspFunction e0.ne' u).trans (Set.indicator_of_mem hu f)
  have q := (Periodic.qParam_tendsto e0).mono_right nhdsWithin_le_nhds
  obtain ⟨n, G, w979360, G2, w792351⟩ := (analyticAt_iff_eventually_differentiableAt.2 ((eventually_nhdsWithin_iff.1
    (w459039.eventually_differentiableAt_cuspFunction_nhds_ne_zero e0 w367924)).mono fun z hz => by
      obtain rfl | h0 := eq_or_ne z 0
      exacts [w459039.differentiableAt_cuspFunction_zero e0 w367924 (IsBigO.of_bound C (hC.mono fun u hu =>
        (norm_indicator_le_norm_self f u).trans (by simpa using NNReal.coe_le_coe.2 hu))), hz h0]
    )).exists_eventuallyEq_pow_smul_nonzero_iff.2 fun h0 => h2 (w278090 h.1
      ((w931733.and (q.eventually h0)).mono fun u hu => hu.1.symm.trans hu.2) u₁ h1)
  refine ⟨n / e, by positivity, G 0, G2, (w979360.continuousAt.tendsto.comp q).congr' ?_⟩
  filter_upwards [w931733, q.eventually w792351] with u a b
  rw [← a, b, sub_zero, smul_eq_mul, show Periodic.qParam e u ^ n = ex (((n / e : ℚ) : ℂ) * u) by
    rw [Periodic.qParam, ← exp_nat_mul, ex]; push_cast; ring_nf, ex, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  rfl

def w917840 (r : ℝ) (y : d → ℂ) : MvPolynomial (Option d) ℚ →+* (v017302 → ℂ) :=
  Pi.ringHom fun u => (MvPolynomial.aeval (w617739 r y u) : _ →ₐ[ℚ] ℂ).toRingHom

theorem w671177 : w849500 r y f ↔ AnalyticOnNhd ℂ f v017302 ∧ (w917840 r y).IsIntegralElem fun u => f u :=
  and_congr_right' (exists_congr fun P => and_congr_right' (Subtype.forall'.trans (Iff.trans
    (forall_congr' fun u => Eq.congr (Polynomial.hom_eval₂ P (w917840 r y) (Pi.evalRingHom (fun _ => ℂ) u)
      fun u => f u).symm rfl) funext_iff.symm)))

theorem w039399 (h : w849500 r y f) (h' : w849500 r y f') : w849500 r y (f + f') :=
  w671177.2 ⟨h.1.add h'.1, (w671177.1 h).2.add _ (w671177.1 h').2⟩
theorem w643466 (h : w849500 r y f) (h' : w849500 r y f') : w849500 r y (f * f') :=
  w671177.2 ⟨h.1.mul h'.1, (w671177.1 h).2.mul _ (w671177.1 h').2⟩
theorem w472915 (h : w849500 r y f) : w849500 r y (-f) := w671177.2 ⟨h.1.neg, (w671177.1 h).2.neg _⟩

theorem w481844 (c : MvPolynomial (Option d) ℚ) : w849500 r y fun u => MvPolynomial.aeval (w617739 r y u) c :=
  w671177.2 ⟨fun u _ => AnalyticAt.aeval_mvPolynomial (fun i => i.rec (by
    change AnalyticAt ℂ (fun u => r * exp (2 * Real.pi * I * u)) u
    fun_prop) fun _ => analyticAt_const) c, (w917840 r y).isIntegralElem_map (x := c)⟩

theorem w604505 {u₀} (hu : u₀ ∈ v017302) (hi : AlgebraicIndependent ℚ (w617739 r y u₀)) (h : w849500 r y f) (h0 : f u₀ = 0) :
    ∀ u ∈ v017302, f u = 0 := by
  obtain ⟨w464246, P, hP, h⟩ := h
  obtain ⟨Q, w087246, w105579⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP.ne_zero 0
  rw [map_zero, sub_zero] at w087246 w105579
  have : ContinuousAt (fun u => Q.eval₂ (MvPolynomial.aeval (w617739 r y u) : _ →ₐ[ℚ] ℂ).toRingHom (f u)) u₀ := by
    simp only [Polynomial.eval₂_eq_sum_range]
    exact tendsto_finset_sum _ fun k _ => ((w481844 _).1 u₀ hu).continuousAt.mul
      ((w464246 u₀ hu).continuousAt.pow k)
  refine w464246.eqOn_zero_of_preconnected_of_eventuallyEq_zero w448661 hu ?_
  filter_upwards [w755986.mem_nhds hu, this.eventually_ne (y := 0) fun e => w105579 (Polynomial.X_dvd_iff.2
    (hi.eq_zero_of_aeval_eq_zero _ (by rwa [h0, Polynomial.eval₂_at_zero] at e)))] with u a b
  have := h u a
  rw [w087246, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at this
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right b)

theorem v485645 {u₀} (hu : u₀ ∈ v017302) (hi : AlgebraicIndependent ℚ (w617739 r y u₀)) : ∃ O : ValuationSubring ℂ,
    ∀ f f', w849500 r y f → w849500 r y f' → f' u₀ ≠ 0 →
      (f =O[comap im atTop] f' → O.valuation (f u₀) ≤ O.valuation (f' u₀)) ∧
      (f =o[comap im atTop] f' → O.valuation (f u₀) < O.valuation (f' u₀)) := by
  have a0 : w849500 r y fun _ => 0 := by simpa using w481844 (r := r) (y := y) 0
  have a1 : w849500 r y fun _ => 1 := by simpa using w481844 (r := r) (y := y) 1
  let B : Subring ℂ :=
    { carrier := {x | ∃ f f', w849500 r y f ∧ w849500 r y f' ∧ f' u₀ ≠ 0 ∧ x = f u₀ / f' u₀ ∧ f =O[comap im atTop] f'}
      zero_mem' := ⟨0, 1, a0, a1, one_ne_zero, (div_one _).symm, isBigO_zero _ _⟩
      one_mem' := ⟨1, 1, a1, a1, one_ne_zero, (div_one _).symm, isBigO_refl _ _⟩
      mul_mem' := by
        rintro _ _ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, w643466 a b, w643466 a' b', mul_ne_zero n n', div_mul_div_comm _ _ _ _, o.mul o'⟩
      add_mem' := by
        rintro _ _ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, w039399 (w643466 a b') (w643466 a' b), w643466 a' b', mul_ne_zero n n', div_add_div _ _ n n',
          (o.mul (isBigO_refl k' _)).add ((isBigO_refl f' _).mul o')⟩
      neg_mem' := by
        rintro _ ⟨f, f', a, a', n, rfl, o⟩
        exact ⟨_, _, w472915 a, a', n, (neg_div _ _).symm, o.neg_left⟩ }
  let 𝔪 : Ideal B :=
    { carrier := {x | ∃ f f', w849500 r y f ∧ w849500 r y f' ∧ f' u₀ ≠ 0 ∧ x = f u₀ / f' u₀ ∧ f =o[comap im atTop] f'}
      zero_mem' := ⟨0, 1, a0, a1, one_ne_zero, (div_one _).symm, isLittleO_zero _ _⟩
      add_mem' := by
        rintro ⟨_, _⟩ ⟨_, _⟩ ⟨f, f', a, a', n, rfl, o⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, w039399 (w643466 a b') (w643466 a' b), w643466 a' b', mul_ne_zero n n', div_add_div _ _ n n',
          (o.mul_isBigO (isBigO_refl k' _)).add ((isBigO_refl f' _).mul_isLittleO o')⟩
      smul_mem' := by
        rintro ⟨_, f, f', a, a', n, rfl, o⟩ ⟨_, _⟩ ⟨k, k', b, b', n', rfl, o'⟩
        exact ⟨_, _, w643466 a b, w643466 a' b', mul_ne_zero n n', div_mul_div_comm _ _ _ _,
          o.mul_isLittleO o'⟩ }
  obtain ⟨O, w802905, w538570⟩ := 𝔪.image_subset_nonunits_valuationSubring ((Ideal.ne_top_iff_one _).2 (by
    rintro ⟨f, f', a, a', n, e, o⟩
    have := w604505 hu hi (w039399 a (w472915 a')) (add_neg_eq_zero.2 (eq_of_div_eq_one e.symm))
    exact isLittleO_irrefl (fun h => n (w278090 a'.1 (h.mono fun _ => not_not.1) u₀ hu)) (o.congr'
      (w995766.mono fun u hu => add_neg_eq_zero.1 (this u hu)) EventuallyEq.rfl)))
  refine ⟨O, fun f f' a a' n => ⟨fun o => ?_, fun o => ?_⟩⟩
  · rw [← div_le_one₀ ((Valuation.pos_iff _).2 n), ← map_div₀]
    exact (O.valuation_le_one_iff _).2 (w802905 ⟨f, f', a, a', n, rfl, o⟩)
  · rw [← div_lt_one₀ ((Valuation.pos_iff _).2 n), ← map_div₀]
    exact O.mem_nonunits_iff.1 (w538570 ⟨⟨_, f, f', a, a', n, rfl, o.isBigO⟩, ⟨f, f', a, a', n, rfl, o⟩, rfl⟩)

theorem w018129 {ρ ρ' : ℚ} (h : ρ' < ρ) : (fun u => ex (ρ * u)) =o[comap im atTop] fun u => ex (ρ' * u) := by
  rw [← isLittleO_norm_norm]
  simp only [ex, norm_exp, Real.isLittleO_exp_comp_exp_comp]
  convert (tendsto_comap (f := im) (x := atTop)).const_mul_atTop (mul_pos Real.two_pi_pos
    (sub_pos.2 (Rat.cast_lt (K := ℝ).2 h))) using 2
  simp
  ring

theorem split {n : ℕ} (x : MvPolynomial (Fin (n + 1)) ℤ) :
    ∃ a b, x = MvPolynomial.rename Fin.succ a + MvPolynomial.X 0 * b := by
  induction x using MvPolynomial.induction_on with
  | C a => exact ⟨MvPolynomial.C a, 0, by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨a', b', rfl⟩ := hq
    exact ⟨a + a', b + b', by rw [map_add]; ring⟩
  | mul_X p i hp =>
    refine i.cases ⟨0, p, by rw [map_zero]; ring⟩ fun i => ?_
    obtain ⟨a, b, rfl⟩ := hp
    exact ⟨a * MvPolynomial.X i, b * MvPolynomial.X i.succ, by rw [map_mul, MvPolynomial.rename_X]; ring⟩

theorem w834188 : w547983 := fun n r y hr hy => by
  have : NeBot (comap im atTop) := atTop_neBot.comap_of_surj im_surjective
  have := (MvPolynomial.basisMonomials (Fin n) ℚ).repr.injective.countable
  have : Countable (Algebra.adjoin ℚ (Set.range y)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact Set.countable_range _
  obtain ⟨t, t1, t2⟩ := (((Algebraic.countable (Algebra.adjoin ℚ (Set.range y)) ℂ).preimage_of_injOn
    (f := fun t : ℝ => r * ex (t * I)) fun a _ b _ e => by
      simpa [ex, norm_exp, hr.ne', Real.pi_ne_zero] using congrArg norm e).dense_compl ℝ).exists_mem_open
      (isOpen_Ioi (a := 0)) Set.nonempty_Ioi
  have hu : t * I ∈ v017302 := by simpa [v017302] using t2
  have hi : AlgebraicIndependent ℚ (w617739 r y (t * I)) := (hy.option_iff_transcendental _).2 t1
  obtain ⟨O, H⟩ := v485645 hu hi
  have ne : ∀ {f k : ℂ → ℂ} {c}, w849500 r y f → c ≠ 0 → Tendsto (fun u => f u / k u) (comap im atTop) (𝓝 c) →
      f (t * I) ≠ 0 := fun a c0 l e => c0 (tendsto_nhds_unique l (tendsto_const_nhds.congr'
    (w995766.mono fun u h => by simp only [w604505 hu hi a e u h, zero_div])))
  refine ⟨_, hi, O, fun x => ?_, hu, fun f => w604505 hu hi, fun f f' ρ ρ' a a' ⟨c, c0, l⟩ ⟨c', w090228, l'⟩ => ?_⟩
  · have a := w481844 (r := r) (y := y) (MvPolynomial.rename (finSuccEquiv n)
      (MvPolynomial.map (algebraMap ℤ ℚ) x))
    have l := ((w009745 (MvPolynomial.rename (finSuccEquiv n) x)).tendsto _).comp (w899953 (r := r) (y := y))
    have a1 := w481844 (r := r) (y := y) 1
    simp only [MvPolynomial.aeval_rename, MvPolynomial.aeval_map_algebraMap, comp_def, map_one] at a l a1
    obtain ⟨w456038, w475049⟩ := H _ _ a a1 one_ne_zero
    rw [map_one] at w456038 w475049
    refine ⟨(O.valuation_le_one_iff _).1 (w456038 (l.isBigO_one ℂ)), fun h => by_contra fun h0 => ?_, ?_⟩
    · have c0 : MvPolynomial.aeval (fun i => (finSuccEquiv n i).elim 0 y) x ≠ 0 := fun e => h0 (by
        obtain ⟨p, b, rfl⟩ := split x
        rw [show p = 0 from w250134.w297603 hy (by simpa [MvPolynomial.aeval_rename, comp_def] using e), map_zero,
          zero_add]
        exact dvd_mul_right _ _)
      exact h.not_ge ((map_one _).ge.trans ((H _ _ a1 a (ne (k := 1) a c0 (by simpa using l))).1
        (isTheta_of_div_tendsto_nhds_ne_zero (by simpa using l) c0).1))
    · rintro ⟨b, rfl⟩
      exact w475049 ((isLittleO_one_iff ℂ).2 (by simpa using l))
  · have s := isTheta_of_div_tendsto_nhds_ne_zero l c0
    have s' := isTheta_of_div_tendsto_nhds_ne_zero l' w090228
    refine ⟨fun h => not_lt.1 fun h' => h.not_gt ((H _ _ a' a (ne a c0 l)).2
      ((s'.2.trans_isLittleO (w018129 h')).trans_isBigO s.1)), fun h => (H _ _ a a' (ne a' w090228 l')).1
      ((s.2.trans ?_).trans s'.1)⟩
    obtain rfl | h := h.eq_or_lt
    exacts [isBigO_refl _ _, (w018129 h).isBigO]

end w810138.w527224.I
