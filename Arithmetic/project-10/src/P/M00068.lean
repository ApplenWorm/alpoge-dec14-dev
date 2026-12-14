module
public import P.M20256

@[expose] public section

namespace w387988

open Filter Topology PowerSeries

section Taylor

private def w792425 (f : ℂ → ℂ) (s : ℂ⟦X⟧) : Prop :=
  ∀ᶠ q in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => coeff n s * q ^ n) (f q)

private lemma w792425.v164575 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [h] with q hq
  simpa [smul_eq_mul, mul_comm] using hq

private lemma w792425.v056301 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) : AnalyticAt ℂ f 0 :=
  h.v164575.analyticAt

private lemma w792425.v633342 {f : ℂ → ℂ} {s s' : ℂ⟦X⟧} (h : w792425 f s) (h' : w792425 f s') :
    s = s' := by
  have e := h.v164575.eq_formalMultilinearSeries h'.v164575
  ext n
  simpa using congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) e

private lemma w792425.congr {f g : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) (e : f =ᶠ[𝓝 0] g) :
    w792425 g s := by
  filter_upwards [h, e] with q hq hfg
  rwa [← hfg]

private lemma w792425.w258938 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) :
    ∀ᶠ q in 𝓝 (0 : ℂ), Summable fun n : ℕ => ‖coeff n s * q ^ n‖ := by
  obtain ⟨r, hr⟩ := h.v164575
  filter_upwards [Metric.eball_mem_nhds (0 : ℂ) hr.r_pos] with q hq
  have := (FormalMultilinearSeries.ofScalars ℂ fun n => coeff n s).summable_norm_apply
    (x := q) (lt_of_lt_of_le hq hr.r_le)
  simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using this

private lemma w542698 (c : ℂ) : w792425 (fun _ => c) (C c) := by
  refine Eventually.of_forall fun q => ?_
  have := hasSum_single (f := fun n : ℕ => coeff n (C c) * q ^ n) 0
    (fun n hn => by simp [coeff_C, hn])
  simpa using this

private lemma w792425.add {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : w792425 f s) (hg : w792425 g t) :
    w792425 (f + g) (s + t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [add_mul] using h1.add h2

private lemma w792425.v121055 {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : w792425 f s) (hg : w792425 g t) :
    w792425 (f - g) (s - t) := by
  filter_upwards [hf, hg] with q h1 h2
  simpa [sub_mul] using h1.sub h2

private lemma w792425.mul {f g : ℂ → ℂ} {s t : ℂ⟦X⟧} (hf : w792425 f s) (hg : w792425 g t) :
    w792425 (f * g) (s * t) := by
  filter_upwards [hf, hg, hf.w258938, hg.w258938] with q h1 h2 n1 w570428
  have e : (fun n : ℕ => coeff n (s * t) * q ^ n) = fun n =>
      ∑ kl ∈ (Finset.HasAntidiagonal.antidiagonal n : Finset (ℕ × ℕ)),
        coeff kl.1 s * q ^ kl.1 * (coeff kl.2 t * q ^ kl.2) := by
    funext n
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl w794563 => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at w794563
    rw [← w794563, pow_add]
    ring
  rw [e, Pi.mul_apply, ← h1.tsum_eq, ← h2.tsum_eq,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm n1 w570428]
  exact (summable_norm_sum_mul_antidiagonal_of_summable_norm n1 w570428).of_norm.hasSum

private lemma w792425.pow {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) (n : ℕ) :
    w792425 (f ^ n) (s ^ n) := by
  induction n with
  | zero => simpa [Pi.one_def] using w542698 1
  | succ n ih => simpa [pow_succ] using ih.mul h

private noncomputable def w791566 (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  mk fun n => iteratedDeriv n f 0 / n.factorial

private lemma w778426 {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    w792425 f (w791566 f) := by
  obtain ⟨r, hr, hfr⟩ := hf.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with q hq
  have := Complex.hasSum_taylorSeries_on_ball hfr.differentiableOn hq
  convert this using 1
  funext n
  simp only [w791566, coeff_mk, sub_zero, smul_eq_mul]
  ring

private lemma w954060 (f : ℂ → ℂ) : constantCoeff (w791566 f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [w791566]

private lemma w792425.v367928 {f : ℂ → ℂ} {s : ℂ⟦X⟧} (h : w792425 f s) :
    w792425 (deriv f) (PowerSeries.derivative s) := by
  have hf := h.v056301
  have hs : s = w791566 f := h.v633342 (w778426 hf)
  suffices e : PowerSeries.derivative s = w791566 (deriv f) by
    rw [e]; exact w778426 hf.deriv
  ext n
  rw [hs, coeff_derivative]
  simp only [w791566, coeff_mk, Nat.factorial_succ, iteratedDeriv_succ']
  push_cast
  field_simp

end Taylor

section w806029

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private noncomputable def w940468 (z : ℂ) : ℂ := L.weierstrassP z - W.b₂ / 12

private noncomputable def w225255 (z : ℂ) : ℂ :=
  (L.derivWeierstrassP z - W.a₁ * w940468 W L z - W.a₃) / 2

private noncomputable def w987397 (z : ℂ) : ℂ :=
  1 + z ^ 2 * L.weierstrassPExcept 0 z - z ^ 2 * W.b₂ / 12

private noncomputable def w284548 (z : ℂ) : ℂ :=
  (-2 + z ^ 3 * L.derivWeierstrassPExcept 0 z - W.a₁ * z * w987397 W L z - W.a₃ * z ^ 3) / 2

private noncomputable def w912500 (z : ℂ) : ℂ := -(z * w987397 W L z) / w284548 W L z

private noncomputable def w605985 (z : ℂ) : ℂ := -z ^ 3 / w284548 W L z

private lemma w571592 (z : ℂ) :
    L.weierstrassPExcept 0 z = L.weierstrassP z - 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def (0 : L.lattice) z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp [sub_eq_add_neg]

private lemma w007534 (z : ℂ) :
    L.derivWeierstrassPExcept 0 z = L.derivWeierstrassP z + 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def (0 : L.lattice) z
  simpa using this

private lemma w139180 {z : ℂ} (hz : z ≠ 0) : w987397 W L z = z ^ 2 * w940468 W L z := by
  rw [w987397, w571592, w940468]
  field_simp
  ring

private lemma w297763 {z : ℂ} (hz : z ≠ 0) : w284548 W L z = z ^ 3 * w225255 W L z := by
  rw [w284548, w139180 W L hz, w007534, w225255]
  field_simp
  ring

private lemma w530651 : w987397 W L 0 = 1 := by simp [w987397]

private lemma w648345 : w284548 W L 0 = -1 := by
  simp [w284548, w530651]

private lemma w924989 : AnalyticAt ℂ (w987397 W L) 0 := by
  have h := L.analyticAt_weierstrassPExcept 0
  unfold w987397
  fun_prop

private lemma w594706 : AnalyticAt ℂ (w284548 W L) 0 := by
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have h' := w924989 W L
  unfold w284548
  fun_prop

private lemma w888263 : AnalyticAt ℂ (w912500 W L) 0 :=
  (analyticAt_id.mul (w924989 W L)).neg.div (w594706 W L)
    (by rw [w648345]; norm_num)

private lemma w475226 : AnalyticAt ℂ (w605985 W L) 0 :=
  (analyticAt_id.pow 3).neg.div (w594706 W L) (by rw [w648345]; norm_num)

private lemma w218567 : w912500 W L 0 = 0 := by simp [w912500]

private lemma w587772 : w605985 W L 0 = 0 := by simp [w605985]

private lemma w406050 {z : ℂ} (hz : z ≠ 0) : w912500 W L z = -w940468 W L z / w225255 W L z := by
  rw [w912500, w139180 W L hz, w297763 W L hz]
  calc -(z * (z ^ 2 * w940468 W L z)) / (z ^ 3 * w225255 W L z)
      = z ^ 3 * -w940468 W L z / (z ^ 3 * w225255 W L z) := by ring
    _ = -w940468 W L z / w225255 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma w701177 {z : ℂ} (hz : z ≠ 0) : w605985 W L z = -1 / w225255 W L z := by
  rw [w605985, w297763 W L hz]
  calc -z ^ 3 / (z ^ 3 * w225255 W L z) = z ^ 3 * -1 / (z ^ 3 * w225255 W L z) := by ring
    _ = -1 / w225255 W L z := mul_div_mul_left _ _ (pow_ne_zero 3 hz)

private lemma w758284 (hW : w266749 W L) {z : ℂ} (hz : z ∉ L.lattice) :
    w225255 W L z ^ 2 + W.a₁ * w940468 W L z * w225255 W L z + W.a₃ * w225255 W L z =
      w940468 W L z ^ 3 + W.a₂ * w940468 W L z ^ 2 + W.a₄ * w940468 W L z + W.a₆ := by
  have h := L.derivWeierstrassP_sq z hz
  rw [hW.1, hW.2] at h
  simp only [w225255, w940468, WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.c₆,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at h ⊢
  linear_combination (1 / 4 : ℂ) * h

end w806029

section Derivative

variable (W : WeierstrassCurve ℂ) (L : PeriodPair)

private lemma w002106 {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP z) z := by
  have := (L.differentiableOn_weierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt
  rwa [L.deriv_weierstrassP] at this

private lemma w130844 {z : ℂ} (hz : z ∉ L.lattice) :
    HasDerivAt L.derivWeierstrassP (deriv L.derivWeierstrassP z) z :=
  (L.differentiableOn_derivWeierstrassP.differentiableAt
    (L.isClosed_lattice.isOpen_compl.mem_nhds hz)).hasDerivAt

private lemma w270038 {z : ℂ} (hz : z ∉ L.lattice)
    (hD : L.derivWeierstrassP z ≠ 0) :
    deriv L.derivWeierstrassP z = 6 * L.weierstrassP z ^ 2 - L.g₂ / 2 := by
  have w579418 : (fun u => L.derivWeierstrassP u ^ 2 -
      (4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    rw [L.derivWeierstrassP_sq u hu]
    ring
  have hP := w002106 L hz
  have h1 := ((w130844 L hz).pow 2).sub
    ((((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃)
  have h2 := (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq w579418
  have h3 := h1.unique h2
  norm_num at h3
  have h4 : L.derivWeierstrassP z *
      (2 * deriv L.derivWeierstrassP z - 12 * L.weierstrassP z ^ 2 + L.g₂) = 0 := by
    linear_combination h3
  rcases mul_eq_zero.mp h4 with h | h
  · exact absurd h hD
  · linear_combination h / 2

private lemma w414188 (X Y D Q : ℂ) (hY : Y ≠ 0) (w227441 : Y = (D - W.a₁ * X - W.a₃) / 2)
    (hQ : Q = 6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    (-D * Y - -X * ((Q - W.a₁ * D) / 2)) / Y ^ 2 =
      1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2 := by
  have hD : D = 2 * Y + W.a₁ * X + W.a₃ := by linear_combination -2 * w227441
  subst hD hQ
  have key : (-(2 * Y + W.a₁ * X + W.a₃) * Y - -X * ((6 * (X + W.b₂ / 12) ^ 2 - W.c₄ / 24 -
      W.a₁ * (2 * Y + W.a₁ * X + W.a₃)) / 2)) / Y ^ 2 -
      (1 - W.a₁ * (-X / Y) - W.a₂ * (-X / Y) ^ 2 - 2 * W.a₃ * (-1 / Y) -
        2 * W.a₄ * (-X / Y) * (-1 / Y) - 3 * W.a₆ * (-1 / Y) ^ 2) =
      -3 * (Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) /
        Y ^ 2 := by
    simp only [WeierstrassCurve.b₂, WeierstrassCurve.c₄, WeierstrassCurve.b₄]
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, mul_zero, zero_div]

private lemma w707973 (X Y : ℂ) (hY : Y ≠ 0)
    (hc : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y = X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) :
    -1 / Y = (-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) + W.a₂ * (-X / Y) ^ 2 * (-1 / Y) +
      W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 + W.a₆ * (-1 / Y) ^ 3 := by
  have key : -1 / Y - ((-X / Y) ^ 3 + W.a₁ * (-X / Y) * (-1 / Y) +
      W.a₂ * (-X / Y) ^ 2 * (-1 / Y) + W.a₃ * (-1 / Y) ^ 2 + W.a₄ * (-X / Y) * (-1 / Y) ^ 2 +
      W.a₆ * (-1 / Y) ^ 3) =
      -(Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆)) / Y ^ 3 := by
    field_simp
    ring
  rw [← sub_eq_zero, key, hc, sub_self, neg_zero, zero_div]

private lemma w691821 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    w284548 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0 := by
  refine Filter.Eventually.and (show ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ from
    L.isOpen_compl_lattice_sdiff.mem_nhds (by simp))
    (((w594706 W L).continuousAt.eventually_ne (by rw [w648345]; norm_num)).and ?_)
  have h := L.analyticAt_derivWeierstrassPExcept 0
  have hc : ContinuousAt (fun z : ℂ => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by
    fun_prop
  exact hc.eventually_ne (by norm_num)

private lemma w111584 {z : ℂ} (hz : z ≠ 0) (hg : z ∈ ((L.lattice : Set ℂ) \ {0})ᶜ ∧
    w284548 W L z ≠ 0 ∧ z ^ 3 * L.derivWeierstrassPExcept 0 z - 2 ≠ 0) :
    z ∉ L.lattice ∧ w225255 W L z ≠ 0 ∧ L.derivWeierstrassP z ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨fun h => h1 ⟨h, hz⟩, fun h => h2 ?_, fun h => h3 ?_⟩
  · rw [w297763 W L hz, h, mul_zero]
  · rw [w007534, h]
    field_simp
    ring

private lemma w715476 (hW : w266749 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    w605985 W L z = w912500 W L z ^ 3 + W.a₁ * w912500 W L z * w605985 W L z +
      W.a₂ * w912500 W L z ^ 2 * w605985 W L z + W.a₃ * w605985 W L z ^ 2 +
      W.a₄ * w912500 W L z * w605985 W L z ^ 2 + W.a₆ * w605985 W L z ^ 3 := by
  filter_upwards [w691821 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [w218567, w587772]
  obtain ⟨w811480, hy, -⟩ := w111584 W L hz hg
  rw [w406050 W L hz, w701177 W L hz]
  exact w707973 W _ _ hy (w758284 W L hW w811480)

private lemma w137509 : HasDerivAt (w912500 W L) 1 0 := by
  have hX := (w924989 W L).differentiableAt.hasDerivAt
  have hY := (w594706 W L).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_id' (0 : ℂ)).mul hX).neg.div hY (by rw [w648345]; norm_num)
  have e : w912500 W L = fun z => -(z * w987397 W L z) / w284548 W L z := rfl
  rw [e]
  convert h using 1
  simp [w530651, w648345]

private lemma w611929 (hW : w266749 W L) : ∀ᶠ z in 𝓝 (0 : ℂ),
    HasDerivAt (w912500 W L) (1 - W.a₁ * w912500 W L z - W.a₂ * w912500 W L z ^ 2 -
      2 * W.a₃ * w605985 W L z - 2 * W.a₄ * w912500 W L z * w605985 W L z -
      3 * W.a₆ * w605985 W L z ^ 2) z := by
  filter_upwards [w691821 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simpa [w218567, w587772] using w137509 W L
  obtain ⟨w811480, hy, hD⟩ := w111584 W L hz hg
  have hP := w002106 L w811480
  have hX : HasDerivAt (w940468 W L) (L.derivWeierstrassP z) z := hP.sub_const _
  have hY : HasDerivAt (w225255 W L)
      ((deriv L.derivWeierstrassP z - W.a₁ * L.derivWeierstrassP z) / 2) z :=
    (((w130844 L w811480).sub (hX.const_mul W.a₁)).sub_const W.a₃).div_const 2
  have hq := hX.neg.div hY hy
  simp only [Pi.neg_apply] at hq
  have heq : (fun u => -w940468 W L u / w225255 W L u) =ᶠ[𝓝 z] w912500 W L := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds w811480] with u hu
    have hu0 : u ≠ 0 := fun h => hu (h ▸ L.lattice.zero_mem)
    rw [w406050 W L hu0]
  rw [w406050 W L hz, w701177 W L hz]
  refine (hq.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  refine w414188 W _ _ _ _ hy rfl ?_ (w758284 W L hW w811480)
  rw [w270038 L w811480 hD, hW.1, w940468]
  ring

private lemma w567262 : ∀ᶠ z in 𝓝 (0 : ℂ), w605985 W L z = w093789 W L z := by
  filter_upwards [w691821 W L] with z hg
  rcases eq_or_ne z 0 with rfl | hz
  · simp [w587772, w093789, L.lattice.zero_mem]
  obtain ⟨w811480, -, -⟩ := w111584 W L hz hg
  simp only [w093789, w811480, ↓reduceIte]
  rw [w701177 W L hz, w225255, w940468, div_div_eq_mul_div]
  ring

end Derivative

theorem w365241 : w082504 := by
  intro W L hW φ g w018247 hg
  have sg : w792425 g φ := hg
  have w230962 : AnalyticAt ℂ g 0 := sg.v056301
  have hg0 : g 0 = 0 := by
    have hs := hasSum_single (f := fun n : ℕ => coeff n φ * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    rw [hg.self_of_nhds.unique hs]
    simpa [coeff_zero_eq_constantCoeff_apply] using w018247
  have hgt : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using w230962.continuousAt.tendsto
  set t := w912500 W L ∘ g
  set w := w605985 W L ∘ g
  have w405653 : AnalyticAt ℂ t 0 :=
    (show AnalyticAt ℂ (w912500 W L) (g 0) by rw [hg0]; exact w888263 W L).comp w230962
  have w689371 : AnalyticAt ℂ w 0 :=
    (show AnalyticAt ℂ (w605985 W L) (g 0) by rw [hg0]; exact w475226 W L).comp w230962
  have st := w778426 w405653
  have w169351 := w778426 w689371
  set w684822 := w791566 t
  set ws := w791566 w
  refine ⟨(w684822, ws), ?_, ?_, ?_⟩
  · unfold w455211
    refine ⟨?_, ?_, ?_⟩
    · simp [w684822, w954060, t, hg0, w218567]
    · simp [ws, w954060, w, hg0, w587772]
    · have w785456 := (((((st.pow 3).add (((w542698 W.a₁).mul st).mul w169351)).add
        (((w542698 W.a₂).mul (st.pow 2)).mul w169351)).add ((w542698 W.a₃).mul (w169351.pow 2))).add
        (((w542698 W.a₄).mul st).mul (w169351.pow 2))).add ((w542698 W.a₆).mul (w169351.pow 3))
      refine w169351.v633342 (w785456.congr ?_)
      filter_upwards [hgt.eventually (w715476 W L hW)] with q hq
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
      exact hq.symm
  · unfold w224765
    refine ⟨w018247, ?_⟩
    have sU := (((((w542698 1).v121055 ((w542698 W.a₁).mul st)).v121055
      ((w542698 W.a₂).mul (st.pow 2))).v121055
      (((w542698 2).mul (w542698 W.a₃)).mul w169351)).v121055
      ((((w542698 2).mul (w542698 W.a₄)).mul st).mul w169351)).v121055
      (((w542698 3).mul (w542698 W.a₆)).mul (w169351.pow 2))
    have e := (st.v367928).v633342 ((sg.v367928.mul sU).congr ?_)
    · rw [e, show (C (2 : ℂ) : ℂ⟦X⟧) = 2 from map_ofNat C 2,
        show (C (3 : ℂ) : ℂ⟦X⟧) = 3 from map_ofNat C 3, map_one]
      rfl
    filter_upwards [hgt.eventually (w611929 W L hW),
      w230962.eventually_analyticAt] with q hT hgq
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, t, w, Function.comp_apply]
    rw [(hT.comp q hgq.differentiableAt.hasDerivAt).deriv]
    ring
  · exact w169351.congr (hgt.eventually (w567262 W L))

end w387988
