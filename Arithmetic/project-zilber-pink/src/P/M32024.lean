import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w975152.K
open Matrix Polynomial Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [f : Fact p.Prime]

theorem w221963 (φ : ℤ_[p] →+* ℂ) (i : Function.Injective φ) (A : Matrix ι ι ℤ_[p]) :
    ∀ z ∈ Subgroup.closure {z : ℂˣ | z.1 ∈ spectrum ℂ (φ.mapMatrix (1 + (2 * p : ℤ_[p]) • A))}, IsOfFinOrder z → z = 1 := by
  obtain ⟨O, w802905, w538570⟩ := Ideal.image_subset_nonunits_valuationSubring (A := φ.range) (.span {(p : φ.range)}) (by
    rw [Ne, Ideal.span_singleton_eq_top, ← map_natCast (RingEquiv.ofBijective φ.rangeRestrict ⟨fun _ _ h =>
      i (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩), MulEquiv.isUnit_map]
    exact PadicInt.p_nonunit)
  have vp : O.valuation (p : ℂ) < 1 := O.mem_nonunits_iff.1 (w538570 ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)
  have w687516 : ∀ k : ℕ, O.valuation (k : ℂ) ≤ 1 := fun k => O.valuation_le_one k
  have v2 : O.valuation (2 * p : ℂ) ≤ O.valuation (p : ℂ) := by rw [map_mul]; exact mul_le_of_le_one_left' (w687516 2)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 f.1.ne_zero
  have u : ∀ {z : ℂ}, O.valuation (z - 1) ≤ O.valuation (2 * p : ℂ) → O.valuation z = 1 := fun h => by
    simpa using O.valuation.map_one_add_of_lt (h.trans_lt (v2.trans_lt vp))
  let G : Subgroup ℂˣ := ⟨⟨⟨{z | O.valuation (z.1 - 1) ≤ O.valuation (2 * p : ℂ)}, fun {a b} x y => by
    convert O.valuation.map_add_le (g := O.valuation (2 * p : ℂ)) (x := a * (b - 1))
      ((map_mul _ _ _).trans_le (u x ▸ (one_mul _).trans_le y)) x using 1
    simp [mul_sub]⟩, by simp⟩, fun {a} x => by
    change O.valuation (a⁻¹.1 - 1) ≤ O.valuation (2 * p : ℂ)
    rwa [← one_mul (O.valuation (a⁻¹.1 - 1)), ← u x, ← map_mul, mul_sub, a.mul_inv, mul_one, O.valuation.map_sub_swap]⟩
  refine fun z m k => by_contra fun n => ?_
  replace m : z ∈ G := (Subgroup.closure_le G).2 (fun z m => by
    obtain ⟨t, e⟩ : ∃ t, z.1 = 1 + 2 * p * t := ⟨(z - 1) / (2 * p), by field_simp; ring⟩
    have : t ∈ spectrum ℂ (φ.mapMatrix A) := fun k => m (by
      convert (IsUnit.map (algebraMap ℂ _) (mul_ne_zero two_ne_zero p0).isUnit).mul k using 1
      rw [spectrum.mem_resolventSet_iff, e, map_add, map_add, map_one, map_one, map_mul _ _ t, mul_sub, add_sub_add_left_eq_sub,
        ← Algebra.smul_def _ (φ.mapMatrix A)]
      congr! 2
      ext; simp [map_ofNat])
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, RingHom.mapMatrix_apply, charpoly_map] at this
    have : t ∈ O := by
      obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := ℂ)).1 ⟨A.charpoly.map (φ.codRestrict O fun a => w802905 ⟨a, rfl⟩),
        A.charpoly_monic.map _, (eval₂_map _ _ t).trans ((eval_map _ _).symm.trans this)⟩
      exact y.2
    change O.valuation (z.1 - 1) ≤ O.valuation (2 * p : ℂ)
    rw [e, add_sub_cancel_left, map_mul _ _ t]
    exact mul_le_of_le_one_right' ((O.valuation_le_one_iff t).2 this)) m
  obtain ⟨l, lp, s, e⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.1 n)
  have o := k.orderOf_pos
  have n1 := pow_ne_one_of_lt_orderOf (x := z) (n := s) (by rintro rfl; omega) (by have := lp.one_lt; nlinarith [Nat.pos_of_mul_pos_left (e ▸ o)])
  have w570428 : (z ^ s).1 ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, ← pow_mul', ← e, pow_orderOf_eq_one, Units.val_one]
  have w074350 : O.valuation ((z ^ s).1 - 1) ≤ O.valuation (2 * p : ℂ) := G.pow_mem m s
  obtain ⟨t, e⟩ : ∃ t : O, (z ^ s).1 = 1 + 2 * p * t := ⟨⟨_, (O.valuation_le_one_iff _).1 ((map_div₀ _ _ _).trans_le
    (div_le_one_of_le₀ w074350 zero_le))⟩, by field_simp; ring⟩
  have b : ∀ k : ℕ, ∃ r : O, (1 + 2 * p * t : ℂ) ^ k = 1 + k * (2 * p * t) + k.choose 2 * (2 * p * t) ^ 2 + (2 * p * t) ^ 3 * r :=
    fun k => k.rec ⟨0, by simp⟩ fun k ⟨r, h⟩ => ⟨r * (1 + 2 * p * t) + k.choose 2, by
      rw [pow_succ, h, Nat.choose_succ_succ' k 1, Nat.choose_one_right]; push_cast; erw [show ((2 : O) : ℂ) = 2 from rfl]; ring⟩
  obtain ⟨r, h⟩ := b l
  rw [← e, w570428, Nat.cast_choose_two] at h
  replace h : (l : ℂ) * (1 + p * (t * (l - 1) : O)) = p * (p * (-(t + t) ^ 2 * r : O)) := mul_left_cancel₀
    (show (2 * p * t : ℂ) ≠ 0 from fun h => n1 (Units.ext (e.trans (by simp [h])))) (by push_cast; linear_combination -h)
  have lt : ∀ a : O, O.valuation (p * a : ℂ) < 1 := fun a =>
    (map_mul _ _ _).trans_lt ((mul_le_of_le_one_right' (O.valuation_le_one a)).trans_lt vp)
  replace h := congrArg O.valuation h
  rw [map_mul, O.valuation.map_one_add_of_lt (lt _), mul_one, map_mul] at h
  rcases eq_or_ne p l with rfl | d
  · exact (lt _).ne ((mul_eq_left₀ (O.valuation.ne_zero_iff.2 p0)).1 h.symm)
  obtain ⟨a, b, c⟩ := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes f.1 lp).2 d)
  refine (O.valuation.map_add_lt (lt a) ((map_mul _ (b : ℂ) l).trans_lt ((mul_le_of_le_one_left' (O.valuation_le_one b)).trans_lt
    (h.trans_lt ((mul_le_of_le_one_left' vp.le).trans_lt (lt _)))))).ne (.trans (congrArg _ ?_) (map_one _))
  exact_mod_cast (mul_comm a p ▸ c :)

theorem w368298 (Q : MvPolynomial (ι × ι) ℂ) (Θ : Matrix ι ι ℂ) (h : ∀ N, X ^ N ∣ MvPolynomial.eval₂ C (fun i => (∑ k ∈ Finset.range N,
    (X : ℂ[X]) ^ k • (((k.factorial : ℂ)⁻¹ • Θ ^ k).map C)) i.1 i.2) Q) (t : ℂ) :
    Q.eval (fun i => NormedSpace.exp (t • Θ) i.1 i.2) = 0 := by
  open scoped Matrix.Norms.Operator in
  have F : ∀ A, AnalyticAt ℂ (fun A : Matrix ι ι ℂ => Q.eval fun i => A i.1 i.2) A := fun A =>
    (AnalyticOnNhd.eval_mvPolynomial Q _ trivial).comp ((LinearMap.pi fun i : ι × ι =>
      entryLinearMap ℂ ℂ i.1 i.2).toContinuousLinearMap.analyticAt A)
  open scoped Matrix.Norms.Operator in
  have E : ∀ t, AnalyticAt ℂ (fun t : ℂ => NormedSpace.exp (t • Θ)) t := fun t =>
    (NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const)
  open scoped Matrix.Norms.Operator in
  have a : AnalyticOnNhd ℂ (fun t : ℂ => Q.eval fun i => NormedSpace.exp (t • Θ) i.1 i.2) .univ := fun t _ => (F _).comp (E t)
  refine a.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (by_contra fun z => ?_) trivial
  obtain ⟨n, g, g1, g2, w731638⟩ := (a 0 trivial).exists_eventuallyEq_pow_smul_nonzero_iff.2 z
  obtain ⟨q, e⟩ := h (n + 1)
  open scoped Matrix.Norms.Operator in
  have b := (((F 1).hasStrictFDerivAt.isBigO_sub.comp_tendsto (k := fun t : ℂ => (NormedSpace.exp (t • Θ),
    ∑ k ∈ Finset.range (n + 1), (k.factorial : ℂ)⁻¹ • (t • Θ) ^ k)) (Continuous.tendsto' (by fun_prop) 0 _ (by
      simp [Finset.sum_range_succ']))).trans ((((NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)).isBigO_sub_partialSum_pow
        (n + 1)).comp_tendsto (Continuous.tendsto' (f := fun t : ℂ => t • Θ) (by fun_prop) 0 _ (zero_smul _ _))).congr_left fun t => by
          simp [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq]; rfl)).trans
    (((ContinuousLinearMap.toSpanSingleton ℂ Θ).isBigO_id (𝓝 0)).norm_norm.pow (n + 1))
  have c : (fun t : ℂ => t ^ n * (g t - t * q.eval t)) =O[𝓝 0] fun t => t ^ n * t := (b.congr' (w731638.mono fun t k => by
    have := (MvPolynomial.hom_eval₂ Q _ (evalRingHom t) _).symm.trans (congrArg (eval t) e)
    rw [show (evalRingHom t).comp C = .id ℂ from RingHom.ext fun _ => eval_C] at this
    refine (congrArg₂ _ k ((congrArg (Q.eval ·) (funext fun i => ?_)).trans this)).trans (by simp; ring)
    simp [Matrix.sum_apply, _root_.smul_pow, mul_left_comm]) (.of_forall fun t => by simp [pow_succ])).of_norm_right
  have d := ((Asymptotics.isBigO_refl (fun t : ℂ => (t ^ n)⁻¹) _).mul (c.mono (nhdsWithin_le_nhds (s := {0}ᶜ)))).congr'
    (eventually_mem_nhdsWithin.mono fun t k => inv_mul_cancel_left₀ (pow_ne_zero n k) _)
    (eventually_mem_nhdsWithin.mono fun t k => inv_mul_cancel_left₀ (pow_ne_zero n k) _)
  exact g2 (by simpa using tendsto_nhds_unique ((g1.continuousAt.sub (continuous_id.mul q.continuous).continuousAt).mono_left
    nhdsWithin_le_nhds) (d.trans_tendsto nhdsWithin_le_nhds))
theorem w737769 (Q : MvPolynomial (ι × ι) ℚ_[p]) (a : Matrix ι ι ℤ_[p]) (b : ℕ → Matrix ι ι ℤ_[p])
    (h : ∀ m i i', (p : ℤ_[p]) ^ m ∣ a i i' - b m i i') :
    Tendsto (fun m => Q.eval fun i : ι × ι => (b m i.1 i.2).1) atTop (𝓝 (Q.eval fun i : ι × ι => (a i.1 i.2).1)) :=
  (Q.continuous_eval.tendsto _).comp (tendsto_pi_nhds.2 fun i => (continuous_subtype_val.tendsto _).comp
    (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => (norm_sub_rev _ _).trans_le (by
      obtain ⟨c, e⟩ := h m i.1 i.2
      rw [e, norm_mul, norm_pow]
      exact mul_le_of_le_one_right (by positivity) c.2)) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _)
        (PadicInt.mem_nonunits.1 PadicInt.p_nonunit)))))
theorem w015122 (u : ℕ → Matrix ι ι ℤ) (h : ∀ m i i', (p : ℤ) ^ m ∣ u (m + 1) i i' - u m i i') :
    ∃ a : Matrix ι ι ℤ_[p], ∀ m i i', (p : ℤ_[p]) ^ m ∣ a i i' - u m i i' :=
  ⟨of fun i i' => PadicInt.ofIntSeq _ (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (h · i i')), fun m i i' =>
    Ideal.mem_span_singleton.1 (PadicInt.ker_toZModPow (p := p) m ▸ (RingHom.sub_mem_ker_iff _).2
      ((PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h · i i') m).trans (map_intCast _ _).symm))⟩
theorem w513737 {κ : Type} (Φ : κ → MvPolynomial ι ℂ) (h : ∀ j, ∃ s, Φ s = ∑ i, .X i ^ j) :
    (MvPolynomial.aeval Φ : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  have e : ∀ k, MvPolynomial.esymm ι ℂ k ∈ (MvPolynomial.aeval Φ : MvPolynomial κ ℂ →ₐ[ℂ] _).range := fun k => by
    induction k using Nat.strong_induction_on with | _ k i => ?_
    rcases eq_or_ne k 0 with rfl | z
    · simp
    rw [← inv_smul_smul₀ (Nat.cast_ne_zero (R := ℂ).2 z) (MvPolynomial.esymm ι ℂ k), Nat.cast_smul_eq_nsmul, nsmul_eq_mul,
      MvPolynomial.mul_esymm_eq_sum]
    exact Subalgebra.smul_mem _ (mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun a m => mul_mem (mul_mem (pow_mem (neg_mem
      (one_mem _)) _) (i _ (Finset.mem_filter.1 m).2)) ⟨.X _, (MvPolynomial.aeval_X _ _).trans (h _).choose_spec⟩)) _
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => exact MvPolynomial.aeval_C Φ a ▸ RingHom.isIntegralElem_map _
  | add _ _ a b => exact a.add _ b
  | mul_X _ i a =>
    obtain ⟨q, b, -, c⟩ := lifts_and_degree_eq_and_monic (f := (MvPolynomial.aeval Φ : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom)
      (p := ∏ i, (X + C (.X i))) (by
        rw [MvPolynomial.prod_C_add_X_eq_sum_esymm]
        exact sum_mem fun k _ => mul_mem (C'_mem_lifts (e k)) (pow_mem (X_mem_lifts _) _)) (monic_prod_of_monic _ _ fun _ _ => monic_X_add_C _)
    exact a.mul _ (neg_neg (MvPolynomial.X i : MvPolynomial ι ℂ) ▸ RingHom.IsIntegralElem.neg _ ⟨q, c, by
      rw [← eval_map, b, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)⟩)
theorem w641148 (ν : AbsoluteValue ℂ ℝ) (w173738 : ∀ n : ℤ, ν n ≤ 1) (h : ν p < 1) : ∃ (φ : ℂ →+* ℂ) (j : ℚ_[p] →+* ℂ),
    ∀ (Q : MvPolynomial ι ℂ) (a : ι → ℤ_[p]) (u : ℕ → ι → ℤ), (∀ m i, (p : ℤ_[p]) ^ m ∣ a i - u m i) →
      Tendsto (fun m => ν (Q.eval fun i => (u m i : ℂ))) atTop (𝓝 0) → Q.eval₂ φ (fun i => j (a i)) = 0 := by
  let B : Subalgebra ℂ (ℕ → ℂ) := ⟨⟨⟨⟨{s | ∃ c, ∀ m, ν (s m) ≤ c}, fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c * d, fun m => (ν.map_mul _ _).trans_le
    (mul_le_mul (a m) (b m) (ν.nonneg _) ((ν.nonneg _).trans (a m)))⟩⟩, ν 1, fun _ => le_rfl⟩, fun ⟨c, a⟩ ⟨d, b⟩ =>
      ⟨c + d, fun m => (ν.add_le _ _).trans (add_le_add (a m) (b m))⟩, ν 0, fun _ => le_rfl⟩, fun c => ⟨ν c, fun _ => le_rfl⟩⟩
  let N : Ideal B := ⟨⟨⟨{s | Tendsto (fun m => ν (s.1 m)) atTop (𝓝 0)}, fun a b => squeeze_zero (fun _ => ν.nonneg _)
    (fun _ => ν.add_le _ _) (by simpa using Tendsto.add a b)⟩, by simp⟩, fun ⟨_, c, a⟩ s b => squeeze_zero (fun _ => ν.nonneg _)
      (fun m => (ν.map_mul _ _).trans_le (mul_le_mul_of_nonneg_right (a m) (ν.nonneg _))) (by simpa using Tendsto.const_mul c b)⟩
  obtain ⟨M, _, le⟩ := N.exists_le_maximal fun e => by simpa using show Tendsto (fun _ => ν 1) atTop _ from e.ge (trivial : (1 : B) ∈ ⊤)
  let := Ideal.Quotient.field M
  have := algebraRat.charZero (AlgebraicClosure (B ⧸ M))
  obtain ⟨ψ⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := ℂ) (L := AlgebraicClosure (B ⧸ M))
    (Cardinal.aleph0_lt_continuum.trans_eq Cardinal.mk_complex.symm) (Cardinal.eq.1 (le_antisymm (Cardinal.mk_le_of_injective
      (algebraMap ℂ _).injective) ((Algebra.IsAlgebraic.cardinalMk_le_max (B ⧸ M) _).trans (max_le ((Cardinal.mk_le_of_surjective
        Ideal.Quotient.mk_surjective).trans ((Cardinal.mk_subtype_le _).trans (by simp))) (by simp [Cardinal.aleph0_le_continuum])))))
  obtain ⟨π, k⟩ : ∃ π : B →+* ℂ, ∀ s ∈ N, π s = 0 := ⟨ψ.symm.toRingHom.comp ((algebraMap _ _).comp (Ideal.Quotient.mk M)), fun s m => by
    simp [Ideal.Quotient.eq_zero_iff_mem.2 (le m)]⟩
  let z : (ℕ → ℤ) →+* B := ((Int.castRingHom ℂ).compLeft ℕ).codRestrict B fun s => ⟨1, fun m => w173738 _⟩
  have c : ∀ s t : ℕ → ℤ, (∀ m, (s m : ZMod (p ^ m)) = t m) → π (z s) = π (z t) := fun s t e => sub_eq_zero.1 (by
    rw [← map_sub, ← map_sub]
    refine k _ (squeeze_zero (fun _ => ν.nonneg _) (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (ν.nonneg _) h))
    obtain ⟨d, e⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (e m).symm
    change ν (s m - t m : ℤ) ≤ _
    simpa [e] using mul_le_of_le_one_right (pow_nonneg (ν.nonneg p) m) (w173738 d))
  choose r hr using fun (a : ℤ_[p]) m => ZMod.intCast_surjective (PadicInt.toZModPow m a)
  let j : ℤ_[p] →+* ℂ := ⟨⟨⟨fun a => π (z (r a)), (c _ 1 (by simp [hr])).trans (by simp)⟩, fun a b =>
    (c _ (r a * r b) (by simp [hr])).trans (by simp)⟩, (c _ 0 (by simp [hr])).trans (by simp), fun a b =>
      (c _ (r a + r b) (by simp [hr])).trans ((π.comp z).map_add _ _)⟩
  refine ⟨π.comp (algebraMap ℂ B), IsLocalization.lift (M := nonZeroDivisors ℤ_[p]) (g := j) fun a => ?_, fun Q a u e t => ?_⟩
  · rw [PadicInt.unitCoeff_spec (nonZeroDivisors.coe_ne_zero a), map_mul, map_pow, map_natCast]
    exact ((Units.isUnit _).map j).mul (pow_ne_zero _ (Nat.cast_ne_zero.2 f.1.ne_zero)).isUnit
  refine .trans (congrArg (Q.eval₂ _) (funext fun i => (IsLocalization.lift_eq _ (a i)).trans (c _ (u · i) fun m => (hr _ m).trans
    (((RingHom.sub_mem_ker_iff _).1 ((PadicInt.ker_toZModPow m).ge (Ideal.mem_span_singleton.2 (e m i)))).trans (map_intCast _ _)))))
    ((MvPolynomial.eval₂_comp_left π _ _ Q).symm.trans (k _ (t.congr fun m => congrArg ν ?_)))
  exact (MvPolynomial.comp_aeval_apply (fun i => z (u · i)) ((Pi.evalAlgHom ℂ _ m).comp B.val) Q).symm
theorem w680848 (φ : MvPolynomial ι ℂ →+* ℂ) : ∃ x : ι → ℂ, ∀ F, φ F = 0 → F.eval x = 0 :=
  let ⟨_, a, b⟩ := (RingHom.ker φ).exists_le_maximal (RingHom.ker_ne_top φ)
  let ⟨x, e⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.1 a
  ⟨x, fun _ h => (e.le (b h)) x rfl⟩

end w581521.w975152.K
