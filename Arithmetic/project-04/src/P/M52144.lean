import Mathlib
import P.M98554

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open UpperHalfPlane ModularForm Filter Topology MatrixGroups SlashInvariantForm
  SlashInvariantFormClass Real Polynomial

namespace w733392.w556726.w379089

noncomputable section

def v798633 (L : PeriodPair) : (Fin 2 → ℤ) ≃ L.lattice :=
  (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv)

lemma v807440 (L : PeriodPair) (v : Fin 2 → ℤ) :
    ((v798633 L v : L.lattice) : ℂ) = (v 1 : ℂ) * L.ω₁ + (v 0 : ℂ) * L.ω₂ := by
  show ((L.latticeEquivProd.symm (v 1, v 0) : L.lattice) : ℂ) = _
  rw [PeriodPair.latticeEquiv_symm_apply]

lemma w376794 (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ))
    (k : ℕ) : L.G k = ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand k v τ := by
  rw [PeriodPair.G, ← (v798633 L).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [v807440, h1, h2, EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
  congr 2
  ring

lemma w593871 (k : ℕ) (hk : 3 ≤ k) (τ : ℍ) :
    ModularForm.E hk τ = (1 / 2 : ℂ) * _root_.eisensteinSeries (N := 1) 0 k τ := rfl

lemma w590326 (L : PeriodPair) (τ : ℍ) (h1 : L.ω₁ = 1) (h2 : L.ω₂ = (τ : ℂ)) (k : ℕ)
    (hk : 3 ≤ k) : L.G k = 2 * riemannZeta k * ModularForm.E hk τ := by
  rw [w376794 L τ h1 h2, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk,
    w593871]
  ring

lemma w501587 (L L' : PeriodPair) (s : ℂ) (h1 : L'.ω₁ = s * L.ω₁) (h2 : L'.ω₂ = s * L.ω₂)
    (k : ℕ) : L'.G k = (s ^ k)⁻¹ * L.G k := by
  let e : L.lattice ≃ L'.lattice :=
    L.latticeEquivProd.toEquiv.trans L'.latticeEquivProd.symm.toEquiv
  have he : ∀ l : L.lattice, ((e l : L'.lattice) : ℂ) = s * l := by
    intro l
    have hl := L.latticeEquiv_symm_apply (L.latticeEquivProd l)
    rw [LinearEquiv.symm_apply_apply] at hl
    show ((L'.latticeEquivProd.symm (L.latticeEquivProd l) : L'.lattice) : ℂ) = _
    rw [PeriodPair.latticeEquiv_symm_apply, h1, h2, hl]
    ring
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [he, mul_pow, mul_inv]

lemma w957642 : Tendsto (fun z : ℍ => E₄ z) atImInfty (𝓝 1) := by
  have w253060 := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hT := (w253060.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
    (fun τ ↦ SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero)
  have h0 := EisensteinSeries.E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp [UpperHalfPlane.qExpansion_coeff] at h0
  rw [h0] at hT
  exact hT

lemma w646833 : w733392.w556726.U.w749136 := by
  intro c
  by_contra w183632
  have w713276 : ∀ τ : ℍ, E₄ τ ^ 3 ≠ c * ModularForm.discriminant τ := fun τ h => w183632 ⟨τ, h⟩
  let D : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)
  have hD : ∀ z, D z = E₄ z ^ 3 - c * ModularForm.discriminant z := by
    intro z
    have hp : (E₄.pow 3) z = E₄ z ^ 3 := by
      rw [ModularForm.coe_pow]
      rfl
    simp [D, CuspForm.coe_discriminant, hp]
  have w564942 : ∀ z, D z ≠ 0 := fun z => by rw [hD]; exact sub_ne_zero.mpr (w713276 z)
  have w267011 : ∀ γ : SL(2, ℤ), (fun z ↦ ModularForm.discriminant z / D z) ∣[(0:ℤ)] γ =
      fun z ↦ ModularForm.discriminant z / D z := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    change (⇑CuspForm.discriminant / ⇑D) ∣[(12:ℤ) - 12] γ = ⇑CuspForm.discriminant / ⇑D
    simp_rw [div_slash_SL2, SL_slash, slash_action_eqn _ _ hγ]
  have hΔ : Tendsto (fun z => ModularForm.discriminant z) atImInfty (𝓝 0) :=
    discriminant_isZeroAtImInfty
  have hD1 : Tendsto (fun z => D z) atImInfty (𝓝 1) := by
    simp_rw [hD]
    simpa using (w957642.pow 3).sub (hΔ.const_mul c)
  have htend : Tendsto (fun z ↦ ModularForm.discriminant z / D z) atImInfty (𝓝 0) := by
    have := hΔ.div hD1 one_ne_zero
    rw [zero_div] at this
    exact this
  let F : ModularForm 𝒮ℒ 0 :=
    { toFun z := ModularForm.discriminant z / D z
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ w267011 γ
      holo' := CuspForm.discriminant.holo'.div D.holo' w564942
      bdd_at_cusps' {c'} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [w267011 γ]
        exact htend.isBigO_one ℝ }
  obtain ⟨k, hk⟩ := ModularFormClass.levelOne_weight_zero_const F
  have hF : Tendsto (⇑F) atImInfty (𝓝 0) := htend
  rw [hk] at hF
  have w532320 : k = 0 := tendsto_const_nhds_iff.mp hF
  have h3 : ModularForm.discriminant UpperHalfPlane.I / D UpperHalfPlane.I = 0 := by
    have := congrFun hk UpperHalfPlane.I
    rw [w532320] at this
    exact this
  exact div_ne_zero (discriminant_ne_zero _) (w564942 _) h3

def w951001 (a b : ℂ) (h : 0 < (b / a).im) : PeriodPair where
  ω₁ := a
  ω₂ := b
  indep := by
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h
    refine LinearIndependent.pair_iff.mpr fun s t hst => ?_
    have hst' : (s : ℂ) + (t : ℂ) * (b / a) = 0 := by
      rw [Complex.real_smul, Complex.real_smul] at hst
      field_simp
      linear_combination hst
    have w588651 := congrArg Complex.im hst'
    have w795422 := congrArg Complex.re hst'
    simp at w588651 w795422
    have ht : t = 0 := by
      rcases w588651 with h1 | h1
      · exact h1
      · exact absurd h1 h.ne'
    subst ht
    simpa using w795422

lemma w576296 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  have := L.indep.ne_zero 0
  simpa using this

lemma v136727 (L : PeriodPair) : (L.ω₂ / L.ω₁).im ≠ 0 := by
  intro h0
  have h1 := w576296 L
  have hr : L.ω₂ / L.ω₁ = ((L.ω₂ / L.ω₁).re : ℂ) := Complex.ext (by simp) (by simp [h0])
  have hω : L.ω₂ = ((L.ω₂ / L.ω₁).re : ℂ) * L.ω₁ := by
    rw [← hr]
    field_simp
  have := LinearIndependent.pair_iff.mp L.indep (L.ω₂ / L.ω₁).re (-1) (by
    rw [Complex.real_smul, Complex.real_smul]
    push_cast
    linear_combination -hω)
  norm_num at this

lemma w572742 (L L' : PeriodPair) (a b c d : ℤ) (w557112 : (a * d - b * c) ^ 2 = 1)
    (h1 : L'.ω₁ = c * L.ω₂ + d * L.ω₁) (h2 : L'.ω₂ = a * L.ω₂ + b * L.ω₁) :
    L'.lattice = L.lattice := by
  have hdet' : ((a : ℂ) * d - b * c) ^ 2 = 1 := by exact_mod_cast w557112
  apply le_antisymm
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · exact PeriodPair.mem_lattice.mpr ⟨d, c, by rw [h1]; ring⟩
    · exact PeriodPair.mem_lattice.mpr ⟨b, a, by rw [h2]; ring⟩
  · rw [PeriodPair.lattice, Submodule.span_le]
    refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
    · refine PeriodPair.mem_lattice.mpr ⟨(a * d - b * c) * a, -((a * d - b * c) * c), ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₁ * hdet'
    · refine PeriodPair.mem_lattice.mpr ⟨-((a * d - b * c) * b), (a * d - b * c) * d, ?_⟩
      rw [h1, h2]
      push_cast
      linear_combination L.ω₂ * hdet'

lemma v141849 (L : PeriodPair) : ∃ L' : PeriodPair, L'.lattice = L.lattice ∧
    0 < (L'.ω₂ / L'.ω₁).im := by
  rcases lt_or_gt_of_ne (v136727 L) with h | h
  · have h' : 0 < (-L.ω₂ / L.ω₁).im := by
      rw [neg_div, Complex.neg_im]
      linarith
    refine ⟨w951001 L.ω₁ (-L.ω₂) h', ?_, h'⟩
    exact w572742 L _ (-1) 0 0 1 (by norm_num) (by simp [w951001]) (by simp [w951001])
  · exact ⟨L, rfl, h⟩

lemma w482019 : w733392.w556726.U.w414772 := by
  intro w763331
  obtain ⟨L, hL, hpos⟩ := v141849 w763331
  let τ : ℍ := ⟨L.ω₂ / L.ω₁, hpos⟩
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
  have h1 := w576296 L
  have hcoe : ((g • τ : ℍ) : ℂ) = ((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    show _ = _
    have e1 : (g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁ = ((g 0 0 : ℂ) * (L.ω₂ / L.ω₁) + g 0 1) * L.ω₁ := by
      field_simp
    have e2 : (g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁ = ((g 1 0 : ℂ) * (L.ω₂ / L.ω₁) + g 1 1) * L.ω₁ := by
      field_simp
    rw [e1, e2, mul_div_mul_right _ _ h1]
  have w842435 : 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im := by
    rw [← hcoe]
    exact (g • τ).im_pos
  refine ⟨w951001 _ _ w842435, ?_, ?_⟩
  · rw [← hL]
    refine w572742 L _ (g 0 0) (g 0 1) (g 1 0) (g 1 1) ?_ rfl rfl
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    rw [this]
    norm_num
  · show 0 < _ ∧ _ ∧ _
    change 0 < (((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).im ∧ |(((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)).re| ≤ 1 / 2 ∧ 1 ≤ ‖((g 0 0 : ℂ) * L.ω₂ + g 0 1 * L.ω₁) /
      ((g 1 0 : ℂ) * L.ω₂ + g 1 1 * L.ω₁)‖
    rw [← hcoe]
    refine ⟨(g • τ).im_pos, hg.2, ?_⟩
    have hn := hg.1
    rw [Complex.normSq_eq_norm_sq] at hn
    nlinarith [norm_nonneg ((g • τ : ℍ) : ℂ)]

lemma w796638 (L L' : PeriodPair) (h : L.lattice = L'.lattice) (k : ℕ) : L.G k = L'.G k := by
  unfold PeriodPair.G
  rw [h]

lemma w726369 : w733392.w556726.U.w562143 := by
  intro L τ h1 h2
  exact ⟨w590326 L τ h1 h2 4 (by norm_num), w590326 L τ h1 h2 6 (by norm_num)⟩

lemma w915803 : w733392.w556726.U.w253659 := by
  intro L L' s _ h1 h2
  simp only [PeriodPair.g₂, PeriodPair.g₃, w501587 L L' s h1 h2, inv_pow]
  constructor <;> ring

lemma w677682 : bernoulli' 6 = 1 / 42 := by
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
  have c1 : Nat.choose 6 1 = 6 := by decide
  have c2 : Nat.choose 6 2 = 15 := by decide
  have w915672 : Nat.choose 6 3 = 20 := by decide
  have w905775 : Nat.choose 6 4 = 15 := by decide
  have w383179 : Nat.choose 6 5 = 6 := by decide
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, h5, c1, c2, w915672, w905775, w383179]

lemma w812639 : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hb : _root_.bernoulli 6 = 1 / 42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num : (6 : ℕ) ≠ 1)]
    exact w677682
  have e : (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 := by norm_num
  rw [e] at h
  rw [h]
  norm_num [hb, Nat.factorial]
  ring

lemma w289857 (A B a b : ℂ) (hA : A ^ 3 ≠ 27 * B ^ 2) (ha : a ^ 3 ≠ 27 * b ^ 2)
    (hr : A ^ 3 * b ^ 2 = a ^ 3 * B ^ 2) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ ^ 4 * A = a ∧ s⁻¹ ^ 6 * B = b := by
  have hμ : ∃ μ : ℂ, μ ≠ 0 ∧ μ ^ 2 * A = a ∧ μ ^ 3 * B = b := by
    by_cases ha0 : a = 0
    · subst ha0
      have w055743 : b ≠ 0 := fun h => ha (by rw [h]; ring)
      have w671926 : A = 0 := by
        have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) w055743
      subst w671926
      have hB0 : B ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (b / B) (by norm_num : 0 < 3)
      refine ⟨μ, ?_, by ring, ?_⟩
      · rintro rfl
        simp [eq_comm, w055743, hB0] at hμ
      · rw [hμ]
        field_simp
    by_cases w055743 : b = 0
    · subst w055743
      have hB0 : B = 0 := by
        have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) ha0
        · exact pow_eq_zero_iff (by norm_num) |>.mp h
      subst hB0
      have w671926 : A ≠ 0 := fun h => hA (by rw [h]; ring)
      obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (a / A) (by norm_num : 0 < 2)
      refine ⟨μ, ?_, ?_, by ring⟩
      · rintro rfl
        simp [eq_comm, ha0, w671926] at hμ
      · rw [hμ]
        field_simp
    have w671926 : A ≠ 0 := by
      rintro rfl
      have : a ^ 3 * B ^ 2 = 0 := by rw [← hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact ha0 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact hA (by rw [pow_eq_zero_iff (by norm_num) |>.mp h]; ring)
    have hB0 : B ≠ 0 := by
      rintro rfl
      have : A ^ 3 * b ^ 2 = 0 := by rw [hr]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact w671926 (pow_eq_zero_iff (by norm_num) |>.mp h)
      · exact w055743 (pow_eq_zero_iff (by norm_num) |>.mp h)
    have w674354 : B * a ≠ 0 := mul_ne_zero hB0 ha0
    refine ⟨b * A / (B * a), div_ne_zero (mul_ne_zero w055743 w671926) w674354, ?_, ?_⟩
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 w674354)]
      linear_combination hr
    · rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 3 w674354)]
      linear_combination b * B * hr
  obtain ⟨μ, hμ0, h2, h3⟩ := hμ
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq μ (by norm_num : 0 < 2)
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp [eq_comm, hμ0] at hx
  refine ⟨x⁻¹, inv_ne_zero hx0, ?_, ?_⟩
  · rw [inv_inv, show x ^ 4 = (x ^ 2) ^ 2 by ring, hx, h2]
  · rw [inv_inv, show x ^ 6 = (x ^ 2) ^ 3 by ring, hx, h3]

lemma w777930 : w733392.w556726.U.w383021 := by
  intro g2 w731638 hdisc
  have hd : g2 ^ 3 - 27 * w731638 ^ 2 ≠ 0 := sub_ne_zero.mpr hdisc
  set c : ℂ := 1728 * g2 ^ 3 / (g2 ^ 3 - 27 * w731638 ^ 2) with w839225
  have hc : c * (g2 ^ 3 - 27 * w731638 ^ 2) = 1728 * g2 ^ 3 := by
    rw [w839225]
    field_simp
  obtain ⟨τ, hτ⟩ := w646833 c
  have w911673 : E₆ τ ^ 2 = E₄ τ ^ 3 - 1728 * ModularForm.discriminant τ := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have hΔ := discriminant_ne_zero τ
  set α : ℂ := 60 * (2 * riemannZeta 4) with w283081
  set β : ℂ := 140 * (2 * riemannZeta 6) with w499597
  have hα : α ^ 3 = 27 * β ^ 2 := by
    rw [w283081, w499597, riemannZeta_four, w812639]
    ring
  have hβ : β ≠ 0 := by
    rw [w499597, w812639]
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (div_ne_zero (pow_ne_zero 6 hπ)
      (by norm_num)))
  have hτ1 : 0 < ((τ : ℂ) / 1).im := by
    rw [div_one]
    exact τ.im_pos
  let w763331 : PeriodPair := w951001 1 τ hτ1
  have hG := w726369 w763331 τ rfl rfl
  have hA : w763331.g₂ = α * E₄ τ := by
    rw [PeriodPair.g₂, hG.1, w283081]
    ring
  have hB : w763331.g₃ = β * E₆ τ := by
    rw [PeriodPair.g₃, hG.2, w499597]
    ring
  have hAB : (α * E₄ τ) ^ 3 ≠ 27 * (β * E₆ τ) ^ 2 := by
    intro h
    apply mul_ne_zero (mul_ne_zero (by norm_num : (27 * 1728 : ℂ) ≠ 0) (pow_ne_zero 2 hβ)) hΔ
    linear_combination h - E₄ τ ^ 3 * hα + 27 * β ^ 2 * w911673
  have hrel : (α * E₄ τ) ^ 3 * w731638 ^ 2 = g2 ^ 3 * (β * E₆ τ) ^ 2 := by
    linear_combination w731638 ^ 2 * E₄ τ ^ 3 * hα - β ^ 2 * (g2 ^ 3 - 27 * w731638 ^ 2) * hτ -
      β ^ 2 * ModularForm.discriminant τ * hc - g2 ^ 3 * β ^ 2 * w911673
  obtain ⟨s, hs, w344415, w874173⟩ := w289857 _ _ g2 w731638 hAB hdisc hrel
  have w925897 : 0 < ((s * τ) / (s * 1)).im := by
    rw [mul_div_mul_left _ _ hs, div_one]
    exact τ.im_pos
  let L1 : PeriodPair := w951001 (s * 1) (s * τ) w925897
  have w890153 := w915803 w763331 L1 s hs rfl rfl
  obtain ⟨L, hL, w418967⟩ := w482019 L1
  refine ⟨L, ?_, ?_, w418967⟩
  · rw [PeriodPair.g₂, w796638 L L1 hL, ← PeriodPair.g₂, w890153.1, hA, w344415]
  · rw [PeriodPair.g₃, w796638 L L1 hL, ← PeriodPair.g₃, w890153.2, hB, w874173]

lemma w513874 (l r P Q : ℂ) (hr : 3 * r = -(1 + l)) (hP : P = 3 * r ^ 2 - l)
    (hQ : Q = l * r - 2 * r ^ 3) :
    (X + C r) ^ 3 - C P * (X + C r) - C Q = X * (X - 1) * (X - C l) := by
  subst hP hQ
  have h3 : (3 : ℂ[X]) * C r = -(1 + C l) := by
    have := congrArg (C : ℂ → ℂ[X]) hr
    simp only [map_mul, map_neg, map_add, map_one] at this
    have w694113 : (C 3 : ℂ[X]) = 3 := map_ofNat C 3
    rw [w694113] at this
    exact this
  simp only [map_sub, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * h3

lemma w864792 : w733392.w556726.U.w075778 := by
  intro l w308160 w239942
  set r : ℂ := v150566 l / 3 with w350856
  have hr : 3 * r = -(1 + l) := by
    rw [w350856, v150566]
    ring
  set P : ℂ := 3 * r ^ 2 - l with hP
  set Q : ℂ := l * r - 2 * r ^ 3 with hQ
  have hdisc : (4 * P) ^ 3 - 27 * (4 * Q) ^ 2 = 16 * l ^ 2 * (l - 1) ^ 2 := by
    have hr' : r = -(1 + l) / 3 := by linear_combination hr / 3
    rw [hP, hQ, hr']
    ring
  have w713276 : (4 * P) ^ 3 ≠ 27 * (4 * Q) ^ 2 := by
    intro h
    have : 16 * l ^ 2 * (l - 1) ^ 2 = 0 := by rw [← hdisc, h]; ring
    have w591485 : l - 1 ≠ 0 := sub_ne_zero.mpr w239942
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 w308160)) (pow_ne_zero 2 w591485) this
  obtain ⟨L, h2, h3, w418967⟩ := w777930 (4 * P) (4 * Q) w713276
  refine ⟨L, w418967, ?_⟩
  rw [w733392.w556726.w069397, h2, h3, f]
  have e1 : 4 * P / 4 = P := by ring
  have e2 : 4 * Q / 4 = Q := by ring
  rw [e1, e2]
  exact w513874 l r P Q hr hP hQ

end

end w733392.w556726.w379089

namespace w733392.w556726

open w733392.w556726.w379089

theorem w577515 : w733392.w556726.U.w749136 := w646833

theorem w215398 : w733392.w556726.U.w562143 := w726369

theorem w175701 : w733392.w556726.U.w253659 := w915803

theorem w269453 : w733392.w556726.U.w414772 := w482019

theorem w578552 : w733392.w556726.U.w383021 := w777930

theorem w708189 : w733392.w556726.U.w075778 := w864792

end w733392.w556726
