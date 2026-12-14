import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex WithLp
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

variable {N n : ℕ}

private lemma w310372 {f g : v506607 N → ℝ} {y : v506607 N} (h : f =ᶠ[𝓝 y] g) (v : v506607 N) :
    w292380 f y v = w292380 g y v := by
  have h' : fderiv ℝ f =ᶠ[𝓝 y] fderiv ℝ g := h.eventuallyEq_nhds.mono fun z hz => hz.fderiv_eq
  simp only [w292380, h'.fderiv_eq]

private lemma w931118 {f g : v506607 N → ℝ} {y : v506607 N} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y)
    (v : v506607 N) : w292380 (fun z => f z + g z) y v = w292380 f y v + w292380 g y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have hg1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ g z :=
    (hg.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z :=
    (hf1.and hg1).mono fun z hz => fderiv_add hz.1 hz.2
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg2 : DifferentiableAt ℝ (fderiv ℝ g) y :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (hf2.hasFDerivAt.add hg2.hasFDerivAt).fderiv
  simp only [w292380, h.fderiv_eq, e, FunLike.coe_add, Pi.add_apply]
  ring

private lemma w217549 {f : v506607 N → ℝ} {y : v506607 N} (hf : ContDiffAt ℝ 2 f y) (a : ℝ) (v : v506607 N) :
    w292380 (fun z => a * f z) y v = a * w292380 f y v := by
  have hf1 : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz => hz.differentiableAt (by norm_num)
  have h : fderiv ℝ (fun z => a * f z) =ᶠ[𝓝 y] fun z => a • fderiv ℝ f z :=
    hf1.mono fun z hz => fderiv_const_mul hz a
  have hf2 : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have e : fderiv ℝ (fun z => a • fderiv ℝ f z) y = a • fderiv ℝ (fderiv ℝ f) y :=
    (hf2.hasFDerivAt.const_smul a).fderiv
  simp only [w292380, h.fderiv_eq, e, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma w904846 (f : v506607 N → ℝ) (y : v506607 N) (a : ℝ) (v : v506607 N) :
    w292380 (fun z => f z + a) y v = w292380 f y v := by
  have h : fderiv ℝ (fun z => f z + a) = fderiv ℝ f := funext fun x => fderiv_add_const a
  simp only [w292380, h]

private def w364652 (y z : v506607 N) : ℝ :=
  1 - ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 / (‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2)

private lemma w273930 (z : v506607 N) : w142498 z = ‖toLp 2 z‖ ^ 2 := by
  simp [w142498, EuclideanSpace.norm_sq_eq]

private lemma w124187 (c : ℂ) (z : v506607 N) : w142498 (c • z) = ‖c‖ ^ 2 * w142498 z := by
  simp [w142498, mul_pow, Finset.mul_sum]

private lemma w500334 (y z : v506607 N) {c : ℂ} (hc : c ≠ 0) : w364652 y (c • z) = w364652 y z := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  simp only [w364652, toLp_smul, inner_smul_right, norm_smul, norm_mul, mul_pow, mul_assoc]
  rw [mul_div_mul_left _ _ hc']

private lemma w785981 {y : v506607 N} (hy : y ≠ 0) : w364652 y y = 0 := by
  have hY : toLp 2 y ≠ 0 := by simpa using hy
  have h : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 hY
  have hn : ‖inner ℂ (toLp 2 y) (toLp 2 y)‖ = ‖toLp 2 y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [w364652, hn, show (‖toLp 2 y‖ ^ 2) ^ 2 = ‖toLp 2 y‖ ^ 2 * ‖toLp 2 y‖ ^ 2 by ring,
    div_self (mul_ne_zero (pow_ne_zero 2 h) (pow_ne_zero 2 h)), sub_self]

private lemma w064025 (y z : v506607 N) : 0 ≤ w364652 y z := by
  have h := norm_inner_le_norm (𝕜 := ℂ) (toLp 2 y) (toLp 2 z)
  have h2 : ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2 ≤ ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2 := by
    rw [← mul_pow, mul_comm]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [w364652, sub_nonneg]
  exact div_le_one_of_le₀ h2 (by positivity)

private lemma w951368 (y : v506607 N) : ContDiffOn ℝ ∞ (w364652 y) {0}ᶜ := by
  by_cases hy : y = 0
  · subst hy
    have h0 : w364652 (0 : v506607 N) = fun _ => 1 := by funext z; simp [w364652]
    rw [h0]
    exact contDiffOn_const
  have hY : ‖toLp 2 y‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hy)
  have h1 : ContDiff ℝ ∞ (fun z : v506607 N => toLp 2 z) := PiLp.contDiff_toLp
  have h2 : ContDiff ℝ ∞ (fun z : v506607 N => inner ℂ (toLp 2 y) (toLp 2 z)) := contDiff_const.inner ℂ h1
  have h3 : ContDiff ℝ ∞ (fun z : v506607 N => ‖inner ℂ (toLp 2 y) (toLp 2 z)‖ ^ 2) := (contDiff_norm_sq ℂ).comp h2
  have h4 : ContDiff ℝ ∞ (fun z : v506607 N => ‖toLp 2 z‖ ^ 2 * ‖toLp 2 y‖ ^ 2) :=
    ((contDiff_norm_sq ℂ).comp h1).mul contDiff_const
  refine contDiffOn_const.sub (h3.contDiffOn.div h4.contDiffOn fun z hz => ?_)
  have w512847 : ‖toLp 2 z‖ ≠ 0 := norm_ne_zero_iff.2 (by simpa using hz)
  positivity

private lemma w568386 {y z : v506607 N} (hy : y ≠ 0) (hz : w364652 y z ≤ 1 / 2) :
    ∃ c : ℂ, c ≠ 0 ∧ ‖c • z - y‖ ^ 2 ≤ 2 * w142498 y * w364652 y z := by
  set Y : EuclideanSpace ℂ (Fin N) := toLp 2 y with w850221
  set Z : EuclideanSpace ℂ (Fin N) := toLp 2 z with w508491
  set p := inner ℂ Y Z with w218842
  have hY : 0 < ‖Y‖ := norm_pos_iff.2 (by simpa [w850221] using hy)
  have hq : 1 / 2 ≤ ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) := by
    simp only [w364652] at hz; linarith
  have w512847 : 0 < ‖Z‖ := by
    rcases (norm_nonneg Z).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hP : 0 < ‖p‖ := by
    rcases (norm_nonneg p).lt_or_eq with h | h
    · exact h
    · rw [← h] at hq; simp at hq; linarith
  have hp : p ≠ 0 := norm_pos_iff.1 hP
  set c : ℂ := ((‖Y‖ ^ 2 : ℝ) : ℂ) / p with w839225
  have hc : c ≠ 0 := div_ne_zero (by exact_mod_cast (pow_pos hY 2).ne') hp
  refine ⟨c, hc, ?_⟩
  have hsup : ‖c • z - y‖ ≤ ‖c • Z - Y‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have := PiLp.norm_apply_le (c • Z - Y) i
    simpa [w850221, w508491] using this
  have w129852 : ‖c‖ = ‖Y‖ ^ 2 / ‖p‖ := by
    rw [w839225, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (pow_pos hY 2)]
  have hinner : RCLike.re (inner ℂ (c • Z) Y) = ‖Y‖ ^ 2 := by
    rw [inner_smul_left, ← inner_conj_symm, ← map_mul, w839225, div_mul_cancel₀ _ hp]
    norm_cast
  have w354342 : ‖c • Z - Y‖ ^ 2 = ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 := by
    rw [@norm_sub_sq ℂ, hinner, norm_smul, w129852]
    field_simp
    ring
  have w654061 : w142498 y = ‖Y‖ ^ 2 := w273930 y
  rw [w654061]
  set q := ‖p‖ ^ 2 / (‖Z‖ ^ 2 * ‖Y‖ ^ 2) with w072005
  have hs : w364652 y z = 1 - q := rfl
  have w094685 : q ≤ 1 := by linarith [w064025 y z]
  have w480655 : 0 < q := by linarith
  have w036682 : ‖Y‖ ^ 2 * ‖Y‖ ^ 2 * ‖Z‖ ^ 2 / ‖p‖ ^ 2 - ‖Y‖ ^ 2 = ‖Y‖ ^ 2 * (1 - q) / q := by
    rw [w072005]
    field_simp
  have w137697 : ‖Y‖ ^ 2 * (1 - q) / q ≤ 2 * ‖Y‖ ^ 2 * (1 - q) := by
    rw [div_le_iff₀ w480655]
    have h1 : 0 ≤ ‖Y‖ ^ 2 * (1 - q) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc ‖c • z - y‖ ^ 2 ≤ ‖c • Z - Y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hsup 2
    _ = _ := w354342
    _ = _ := w036682
    _ ≤ _ := w137697
    _ = _ := by rw [hs]

private lemma w918202 (hSup : w733850) (hMin : w130597) (C : w109341 N n) (δ : ℝ) (hn : 0 < n)
    {ι : Type} (s : Finset ι) (φ : ι → v506607 N → ℝ) : (∀ i ∈ s, C.w570344 δ (φ i)) →
    ∀ η > 0, ∃ χ, C.w570344 δ χ ∧ ∀ i ∈ s, ∀ z ∈ C.w715738, χ z ≤ φ i z + η := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro _ η _
    obtain ⟨c, hc⟩ := (hSup N n C δ hn).1
    exact ⟨_, hc, by simp⟩
  | insert a s ha ih =>
    intro hφ η hη
    obtain ⟨χ₀, hχ₀, hle⟩ := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (η / 2) (half_pos hη)
    have ha' := hφ a (Finset.mem_insert_self a s)
    obtain ⟨χ, hχ, w064682⟩ :=
      hMin N n C δ χ₀ (φ a) (η / 2) hn (half_pos hη) hχ₀ ha'.1 fun z hz _ => ha'.2 z hz
    refine ⟨χ, hχ, fun i hi z hz => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · linarith [(w064682 z hz).2]
    · linarith [(w064682 z hz).1, hle i hi z hz]

private lemma w584023 {z : v506607 N} (hz : z ≠ 0) : 0 < w142498 z := by
  rw [w273930]
  have : toLp 2 z ≠ 0 := by simpa using hz
  positivity

theorem w247217 : w940429 := by
  intro _ w501723 w740395 w819823 hSup hMin N n C δ ψ y hn hψ hy w800715
  have hyp : y ∈ C.w715738 := by
    obtain ⟨_, hF, -⟩ := hy
    exact hF.1
  have hy0 : y ≠ 0 := hyp.1
  have w269974 : ∀ z ∈ C.w715738, ∀ c : ℂ, c ≠ 0 → c • z ∈ C.w715738 := fun z hz c hc =>
    (((w740395 N n C.toCone).2.2 z hz).1 c hc).1
  have hopen : ∀ z : v506607 N, z ≠ 0 → ({0}ᶜ : Set (v506607 N)) ∈ 𝓝 z := fun z hz =>
    isOpen_compl_singleton.mem_nhds hz
  obtain ⟨w009972, w604525, hloc⟩ := (hSup N n C δ hn).2.2.2 ψ hψ {y} (Set.singleton_subset_iff.2 hyp)
    isCompact_singleton fun z hz => by rw [Set.mem_singleton_iff.1 hz]; exact hy
  rw [nhdsSet_singleton, Metric.eventually_nhds_iff] at hloc
  obtain ⟨ρ₁, w784983, hloc⟩ := hloc
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at w800715
  obtain ⟨ρ₂, w885717, w800715⟩ := w800715
  set ρ := min ρ₁ ρ₂ with hρ
  have w083854 : 0 < ρ := lt_min w784983 w885717
  have hny : 0 < w142498 y := w584023 hy0
  set r₂ := min (1 / 2) (ρ ^ 2 / (4 * w142498 y)) with hr₂
  have w953433 : 0 < r₂ := lt_min (by norm_num) (by positivity)
  have w254996 : r₂ ≤ 1 / 2 := min_le_left _ _
  set r₁ := r₂ / 2 with hr₁
  have w896346 : 0 < r₁ := by positivity
  have w752278 : ∀ z ∈ C.w715738, w364652 y z ≤ r₂ → ∃ c : ℂ, c ≠ 0 ∧ c • z ∈ C.w715738 ∧ dist (c • z) y < ρ := by
    intro z hz w101753
    obtain ⟨c, hc, hle⟩ := w568386 hy0 (w101753.trans w254996)
    refine ⟨c, hc, w269974 z hz c hc, ?_⟩
    rw [dist_eq_norm]
    have h1 : 2 * w142498 y * w364652 y z ≤ ρ ^ 2 / 2 := by
      calc 2 * w142498 y * w364652 y z ≤ 2 * w142498 y * (ρ ^ 2 / (4 * w142498 y)) := by
            gcongr; exact w101753.trans (min_le_right _ _)
        _ = ρ ^ 2 / 2 := by field_simp; ring
    nlinarith [norm_nonneg (c • z - y)]
  have w529458 : v935088 (w364652 y) := ⟨w951368 y, fun c z hc => w500334 y z hc⟩
  obtain ⟨w774495, hbg⟩ := (w819823 N n C δ _ w529458).2.1
  set σ := w009972 / (|w774495| + 1) with w978826
  have hσ : 0 < σ := by positivity
  have w040943 : σ ≤ w009972 := div_le_self w604525.le (by linarith [abs_nonneg w774495])
  have w993744 : σ * |w774495| ≤ w009972 := by
    rw [w978826, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg w774495]
  set ε := σ * r₁ / 8 with w262948
  have hε : 0 < ε := by positivity
  obtain ⟨K, w423438⟩ : ∃ K : Set (v506607 N), K = {z ∈ C.w715738 | w142498 z = 1} ∩ w364652 y ⁻¹' Icc r₁ r₂ :=
    ⟨_, rfl⟩
  have hK : IsCompact K := by
    have hK0 : IsCompact {z ∈ C.w715738 | w142498 z = 1} := (w740395 N n C.toCone).1
    have hsub : {z ∈ C.w715738 | w142498 z = 1} ⊆ {0}ᶜ := fun z hz => hz.1.1
    have w005232 : IsClosed K := w423438 ▸
      ((w951368 y).continuousOn.mono hsub).preimage_isClosed_of_isClosed hK0.isClosed isClosed_Icc
    exact hK0.of_isClosed_subset w005232 (w423438 ▸ inter_subset_left)
  have hcov : ∀ z ∈ K, ∃ φ, C.w570344 δ φ ∧ φ z < ψ z + ε := by
    intro z hz
    rw [w423438] at hz
    obtain ⟨c, hc, hcz, hdist⟩ := w752278 z hz.1.1 hz.2.2
    obtain ⟨φ, hφ, hlt⟩ := w800715 (hdist.trans_le (min_le_right _ _)) hcz ε hε
    refine ⟨φ, hφ, ?_⟩
    rwa [hφ.1.2 c z hc, hψ.2 c z hc] at hlt
  choose! Φ hΦ w599258 using hcov
  obtain ⟨t, w858620, w216465⟩ := hK.elim_nhds_subcover (fun z => {w | Φ z w < ψ w + ε}) fun z hz => by
    have w333658 : z ≠ 0 := by rw [w423438] at hz; exact hz.1.1.1
    have h1 : ContinuousAt (Φ z) z := (hΦ z hz).1.1.continuousOn.continuousAt (hopen z w333658)
    have h2 : ContinuousAt ψ z := hψ.1.continuousOn.continuousAt (hopen z w333658)
    exact h1.eventually_lt (h2.add continuousAt_const) (w599258 z hz)
  obtain ⟨χ, hχ, w064682⟩ := w918202 hSup hMin C δ hn t Φ (fun i hi => hΦ i (w858620 i hi)) ε hε
  have w206498 : ∀ z ∈ C.w715738, r₁ ≤ w364652 y z → w364652 y z ≤ r₂ → χ z < ψ z + 2 * ε := by
    intro z hz h1 h2
    have w143865 : 0 < w142498 z := w584023 hz.1
    have hs : 0 < Real.sqrt (w142498 z) := Real.sqrt_pos.2 w143865
    obtain ⟨c, w839225⟩ : ∃ c : ℂ, c = (((Real.sqrt (w142498 z))⁻¹ : ℝ) : ℂ) := ⟨_, rfl⟩
    have hc : c ≠ 0 := by rw [w839225]; exact_mod_cast (inv_pos.2 hs).ne'
    have hcz : c • z ∈ K := by
      rw [w423438]
      refine ⟨⟨w269974 z hz c hc, ?_⟩, ?_⟩
      · rw [w124187, w839225, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), inv_pow,
          Real.sq_sqrt w143865.le, inv_mul_cancel₀ w143865.ne']
      · show w364652 y (c • z) ∈ Icc r₁ r₂
        rw [w500334 y z hc]
        exact ⟨h1, h2⟩
    obtain ⟨i, hi, hwi⟩ := mem_iUnion₂.1 (w216465 hcz)
    have h3 := w064682 i hi (c • z) (w269974 z hz c hc)
    have h4 : Φ i (c • z) < ψ (c • z) + ε := hwi
    rw [hχ.1.2 c z hc] at h3
    rw [hψ.2 c z hc] at h4
    linarith
  obtain ⟨w279863, w080484⟩ := (w819823 N n C δ ψ hψ).2.1
  obtain ⟨w486017, w192955⟩ := (w819823 N n C δ χ hχ.1).2.1
  set M := |w279863| + |w486017| + 4 * ε + ε + 1 with hM
  have w646646 : 0 ≤ M := by positivity
  obtain ⟨w920889, w786693⟩ : ∃ f : v506607 N → ℝ, f = fun z => Real.smoothTransition ((w364652 y z - r₁) / (r₂ - r₁)) :=
    ⟨_, rfl⟩
  have w119110 : ContDiffOn ℝ ∞ w920889 {0}ᶜ := w786693 ▸
    Real.smoothTransition.contDiff.comp_contDiffOn (((w951368 y).sub contDiffOn_const).div_const _)
  have w142084 : ∀ z, 0 ≤ w920889 z := fun z => by rw [w786693]; exact Real.smoothTransition.nonneg _
  have hr : 0 < r₂ - r₁ := by rw [hr₁]; linarith
  obtain ⟨ψ', w839751⟩ : ∃ f : v506607 N → ℝ, f = fun z => ψ z + σ * w364652 y z + M * w920889 z - 4 * ε := ⟨_, rfl⟩
  have w213184 : v935088 ψ' := by
    refine ⟨w839751 ▸ ((hψ.1.add (contDiffOn_const.mul (w951368 y))).add
      (contDiffOn_const.mul w119110)).sub contDiffOn_const, fun c z hc => ?_⟩
    rw [w839751, w786693]
    simp only [hψ.2 c z hc, w500334 y z hc]
  have w500537 : ∀ z ∈ C.w715738, ψ' z ≤ χ z + ε → C.w150587 δ ψ' z := by
    intro z hz hle
    have hg0 := w064025 y z
    rcases lt_or_ge (w364652 y z) r₁ with h1 | h1
    · obtain ⟨c, hc, hcz, hdist⟩ := w752278 z hz (h1.le.trans (by rw [hr₁]; linarith))
      have hw0 : c • z ≠ 0 := hcz.1
      have w731111 : w364652 y (c • z) < r₁ := by rw [w500334 y z hc]; exact h1
      have w807491 : ψ (c • z) - w009972 ≤ ψ' (c • z) := by
        rw [w839751]
        simp only
        have h2 := mul_nonneg hσ.le (w064025 y (c • z))
        have h3 := mul_nonneg w646646 (w142084 (c • z))
        have h4 : 4 * ε ≤ w009972 := by
          rw [w262948, hr₁]
          nlinarith
        linarith
      have w000881 : ψ' =ᶠ[𝓝 (c • z)] fun u => (ψ u + σ * w364652 y u) + -(4 * ε) := by
        have hcont : ContinuousAt (w364652 y) (c • z) :=
          (w951368 y).continuousOn.continuousAt (hopen _ hw0)
        filter_upwards [hcont.eventually_lt continuousAt_const w731111] with u hu
        have h2 : w920889 u = 0 := by
          rw [w786693]
          exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
        rw [w839751]
        simp only [h2]
        ring
      have w100110 : ContDiffAt ℝ 2 ψ (c • z) := (hψ.1.contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have hg2 : ContDiffAt ℝ 2 (w364652 y) (c • z) :=
        ((w951368 y).contDiffAt (hopen _ hw0)).of_le (WithTop.coe_le_coe.2 le_top)
      have w052155 : ∀ V, C.v864413 (c • z) V →
          w292380 ψ' (c • z) V ≤ w292380 ψ (c • z) V + w009972 * w189011 (c • z) V := by
        intro V _
        rw [w310372 w000881, w904846,
          w931118 w100110 (g := fun u => σ * w364652 y u) (contDiffAt_const.mul hg2), w217549 hg2]
        have hF := (((w501723 N 0).2 (c • z) hw0).2 V).2.1
        have hb := ((hbg (c • z) hcz).2 V).2.1
        have h5 : w292380 (w364652 y) (c • z) V ≤ |w774495| * w189011 (c • z) V :=
          (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right (le_abs_self w774495) hF))
        have w911673 : σ * w292380 (w364652 y) (c • z) V ≤ w009972 * w189011 (c • z) V :=
          calc _ ≤ σ * (|w774495| * w189011 (c • z) V) := mul_le_mul_of_nonneg_left h5 hσ.le
            _ = (σ * |w774495|) * w189011 (c • z) V := by ring
            _ ≤ w009972 * w189011 (c • z) V := mul_le_mul_of_nonneg_right w993744 hF
        linarith
      have hw := hloc (hdist.trans_le (min_le_left _ _)) hcz ψ' w807491 w052155
      have h2 := ((hSup N n C δ hn).2.2.1 ψ' w213184 (c • z) hcz).1 c⁻¹ (inv_ne_zero hc) hw
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at h2
    · exfalso
      rw [w839751] at hle
      simp only at hle
      rcases le_or_gt (w364652 y z) r₂ with h2 | h2
      · have h3 := w206498 z hz h1 h2
        have h4 : σ * r₁ ≤ σ * w364652 y z := mul_le_mul_of_nonneg_left h1 hσ.le
        have h5 := mul_nonneg w646646 (w142084 z)
        linarith
      · have h3 : w920889 z = 1 := by
          rw [w786693]
          exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hr).2 (by linarith))
        rw [h3] at hle
        have h4 := (w080484 z hz).1
        have h5 := (w192955 z hz).1
        have w911673 := mul_nonneg hσ.le hg0
        have h7 := neg_abs_le (ψ z)
        have w376869 := le_abs_self (χ z)
        have w004267 := le_abs_self w279863
        have w754179 := le_abs_self w486017
        have w206190 := abs_le.1 h4
        have h12 := abs_le.1 h5
        linarith [w206190.1, h12.2]
  obtain ⟨χ', hχ', w428763⟩ := hMin N n C δ χ ψ' ε hn hε hχ w213184 w500537
  refine ⟨χ', hχ', ?_⟩
  have h1 := (w428763 y hyp).2
  have hgy : w364652 y y = 0 := w785981 hy0
  have hsy : w920889 y = 0 := by
    rw [w786693]
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [w839751] at h1
  simp only [hgy, hsy] at h1
  linarith

end w439130.w772194.v795747
