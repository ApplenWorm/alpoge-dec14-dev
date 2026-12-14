import P.M40020

open MeasureTheory ENNReal

namespace w439130.w705092.Order

private lemma w681505 {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℂ}
    (hf : MemLp f 2 μ) : ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ = ‖hf.toLp f‖ₑ ^ 2 := by
  rw [Lp.enorm_toLp]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := 2) two_ne_zero hf.aestronglyMeasurable
  simpa using h.symm


theorem w891067 : w549413 := by
  intro Y _ μ _ A V _ hV hA hmem
  let T : V →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun f => (hmem f f.2).1.toLp f
      map_add' := fun f g => by rw [← MemLp.toLp_add]; rfl
      map_smul' := fun c f => by rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; rfl }
  have hT : ∀ f : V, T f = (hmem f f.2).1.toLp f := fun f => rfl
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h1 : (f : Y → ℂ) =ᵐ[μ] 0 := by
      have h2 := (hmem f f.2).1.coeFn_toLp
      rw [← hT, hf] at h2
      exact h2.symm.trans (Lp.coeFn_zero ℂ 2 μ)
    exact Subtype.ext ((hmem f f.2).2 h1)
  let E := LinearEquiv.ofInjective T hinj
  let n := Module.finrank ℂ (LinearMap.range T)
  let b := stdOrthonormalBasis ℂ (LinearMap.range T)
  have hn : Module.finrank ℂ V = n := E.finrank_eq
  have hnpos : 0 < n := by
    have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hV
    rw [← hn]
    exact Module.finrank_pos
  let e : Fin n → V := fun i => E.symm (b i)
  have w706548 : ∀ i, T (e i) = (b i : Lp ℂ 2 μ) := fun i =>
    congrArg Subtype.val (E.apply_symm_apply (b i))
  have hb : ∀ i, ‖(b i : Lp ℂ 2 μ)‖ₑ = 1 := fun i => by
    rw [← ofReal_norm, Submodule.norm_coe, b.orthonormal.1 i, ofReal_one]
  let K : Y → ℝ≥0∞ := fun y => ∑ i, ‖(e i : Y → ℂ) y‖ₑ ^ 2
  have hK : ∫⁻ y, K y ∂μ = n := by
    rw [lintegral_finsetSum']
    · calc ∑ i, ∫⁻ y, ‖(e i : Y → ℂ) y‖ₑ ^ 2 ∂μ = ∑ _i : Fin n, (1 : ℝ≥0∞) :=
            Finset.sum_congr rfl fun i _ => by
              rw [w681505 (hmem _ (e i).2).1, ← hT, w706548, hb, one_pow]
        _ = n := by simp
    · intro i _
      exact (hmem _ (e i).2).1.aestronglyMeasurable.enorm.pow_const 2
  have hμ : μ ≠ 0 := by
    intro hμ0
    apply hV
    rw [Submodule.eq_bot_iff]
    intro f hf
    have h0 : f = 0 := (hmem f hf).2 (by rw [hμ0, ae_zero]; exact Filter.eventually_bot)
    exact h0
  obtain ⟨y, hyA, hy⟩ := exists_notMem_null_laverage_le hμ (hK ▸ natCast_ne_top n) hA
  rw [Set.notMem_compl_iff] at hyA
  rw [laverage_eq, hK] at hy
  have w069185 : μ Set.univ ≠ 0 := Measure.measure_univ_ne_zero.2 hμ
  have hμt : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
  have h1 : (n : ℝ≥0∞) ≤ μ Set.univ * K y := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl w069185) (Or.inl hμt)] at hy
    rwa [mul_comm]
  have w668188 : K y ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => pow_ne_top enorm_ne_top
  have hK0 : K y ≠ 0 := by
    intro h
    rw [h, mul_zero, nonpos_iff_eq_zero, Nat.cast_eq_zero] at h1
    omega
  set s := (K y).toReal with w333378
  have hs : s = ∑ i, ‖(e i : Y → ℂ) y‖ ^ 2 := by
    rw [w333378, ENNReal.toReal_sum fun i _ => pow_ne_top enorm_ne_top]
    simp
  have w533691 : 0 < s := ENNReal.toReal_pos hK0 w668188
  let a : Fin n → ℂ := fun i => starRingEnd ℂ ((e i : Y → ℂ) y) / (Real.sqrt s : ℂ)
  let c : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
  let f : V := ∑ i, a i • e i
  have w286934 : T f = ((b.repr.symm c : LinearMap.range T) : Lp ℂ 2 μ) := by
    rw [← b.sum_repr_symm]
    simp [f, c, map_sum, map_smul, w706548]
    rfl
  have hnorm : ‖(b.repr.symm c : LinearMap.range T)‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map]
    have h2 : ‖c‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h3 : ∀ i, ‖c i‖ ^ 2 = ‖(e i : Y → ℂ) y‖ ^ 2 / s := fun i => by
        simp [c, a, div_pow, Real.sq_sqrt w533691.le]
      simp_rw [h3]
      rw [← Finset.sum_div, ← hs, div_self w533691.ne']
    nlinarith [norm_nonneg c]
  have hfy : (f : Y → ℂ) y = (Real.sqrt s : ℂ) := by
    calc (f : Y → ℂ) y = ∑ i, a i * (e i : Y → ℂ) y := by simp [f]
      _ = ∑ i, ((‖(e i : Y → ℂ) y‖ ^ 2 : ℝ) : ℂ) / (Real.sqrt s : ℂ) :=
          Finset.sum_congr rfl fun i _ => by
            simp only [a]
            rw [div_mul_eq_mul_div, Complex.conj_mul']
            push_cast
            rfl
      _ = ((s : ℝ) : ℂ) / (Real.sqrt s : ℂ) := by rw [← Finset.sum_div, hs]; push_cast; rfl
      _ = (Real.sqrt s : ℂ) := by rw [← Complex.ofReal_div, Real.div_sqrt]
  refine ⟨f, f.2, ?_, y, hyA, ?_⟩
  · rw [w681505 (hmem f f.2).1, ← hT, w286934, ← ofReal_norm,
      Submodule.norm_coe, hnorm]
    simp
  · rw [hfy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt w533691.le,
      hn, measureReal_def]
    have h4 := ENNReal.toReal_mono (mul_ne_top hμt w668188) h1
    rwa [toReal_mul, toReal_natCast] at h4

end w439130.w705092.Order
