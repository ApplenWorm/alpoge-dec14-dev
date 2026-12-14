module

public import P.M22568
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

public section

namespace w387988

open UpperHalfPlane ModularForm EisensteinSeries Filter Topology

open scoped MatrixGroups

private lemma w083589 : bernoulli 6 = 1 / 42 := by
  have h1 : Nat.choose 6 1 = 6 := by decide
  have h2 : Nat.choose 6 2 = 15 := by decide
  have h3 : Nat.choose 6 3 = 20 := by decide
  have h4 : Nat.choose 6 4 = 15 := by decide
  have h5 : Nat.choose 6 5 = 6 := by decide
  have w957859 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
  norm_num [Finset.sum_range_succ, h1, h2, h3, h4, h5, w957859]

private lemma w812639 : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [w083589] at h
  norm_num [Nat.factorial] at h
  rw [h]
  ring

private lemma w896764 :
    (120 * riemannZeta 4) ^ 3 = 27 * (280 * riemannZeta 6) ^ 2 := by
  rw [riemannZeta_four, w812639]
  ring

private noncomputable def w863781 (τ : ℍ) (u : ℂ) (hu : u ≠ 0) : PeriodPair where
  ω₁ := u⁻¹ * τ
  ω₂ := u⁻¹
  indep := by
    refine LinearIndependent.pair_iff.mpr fun s t h ↦ ?_
    simp only [Complex.real_smul] at h
    have h' : (s : ℂ) * τ + t = 0 := by
      calc (s : ℂ) * τ + t = u * ((s : ℂ) * (u⁻¹ * τ) + t * u⁻¹) := by field_simp
        _ = 0 := by rw [h, mul_zero]
    have w588651 := congrArg Complex.im h'
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im, UpperHalfPlane.coe_im] at w588651
    have hs : s = 0 := by
      rcases mul_eq_zero.mp w588651 with hs | hs
      · exact hs
      · exact absurd hs τ.im_pos.ne'
    subst hs
    refine ⟨rfl, ?_⟩
    simpa using h'

private lemma w079981 (τ : ℍ) {u : ℂ} (hu : u ≠ 0) {k : ℕ} (hk : 3 ≤ k) :
    (w863781 τ u hu).G k = u ^ k * (2 * riemannZeta k * E hk τ) := by
  set L := w863781 τ u hu
  have h1 : L.G k = ∑' x : ℤ × ℤ, u ^ k * eisSummand k ![x.1, x.2] τ := by
    rw [PeriodPair.G, ← L.latticeEquivProd.symm.toEquiv.tsum_eq]
    refine tsum_congr fun x ↦ ?_
    rw [LinearEquiv.coe_toEquiv, L.latticeEquiv_symm_apply]
    simp only [L, w863781, eisSummand, Matrix.cons_val_zero, Matrix.cons_val_one,
      zpow_neg, zpow_natCast]
    rw [show (x.1 : ℂ) * (u⁻¹ * τ) + x.2 * u⁻¹ = u⁻¹ * (x.1 * τ + x.2) by ring, mul_pow,
      mul_inv, inv_pow, inv_inv]
  have h2 : ∑' x : ℤ × ℤ, eisSummand k ![x.1, x.2] τ = ∑' v : Fin 2 → ℤ, eisSummand k v τ := by
    rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    simp [finTwoArrowEquiv_symm_apply]
  have h3 : E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := by
    rw [show E hk τ = (1 / 2 : ℂ) • eisensteinSeriesSIF (N := 1) 0 k τ from rfl,
      eisensteinSeriesSIF_apply, smul_eq_mul]
  rw [h1, tsum_mul_left, h2, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ, h3]
  ring

private noncomputable def w406230 (a b : ℂ) : ModularForm 𝒮ℒ 12 :=
  a • ModularForm.mcast (by decide) (E₄.pow 3) - b • ModularForm.mcast (by decide) (E₆.pow 2)

private lemma w493487 (a b : ℂ) (z : ℍ) :
    w406230 a b z = a * E₄ z ^ 3 - b * E₆ z ^ 2 := by
  simp only [w406230, sub_apply, smul_apply, ModularForm.coe_mcast,
    ModularForm.coe_pow, Pi.pow_apply, smul_eq_mul]

private lemma w764103 (a b : ℂ) :
    Tendsto (w406230 a b) atImInfty (𝓝 (a - b)) := by
  have h4 := tendsto_E_atImInfty (k := 4)
  have w911673 := tendsto_E_atImInfty (k := 6)
  have := ((h4.pow 3).const_mul a).sub ((w911673.pow 2).const_mul b)
  simp only [one_pow, mul_one] at this
  refine this.congr fun z ↦ ?_
  rw [w493487]

private lemma w439723 {a b : ℂ} (hab : a ≠ b) :
    ∃ τ : ℍ, w406230 a b τ = 0 := by
  by_contra! hF
  set F := w406230 a b
  have w267011 : ∀ γ : SL(2, ℤ), (⇑CuspForm.discriminant / ⇑F) ∣[(0 : ℤ)] γ =
      ⇑CuspForm.discriminant / ⇑F := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    rw [show (0 : ℤ) = 12 - 12 by norm_num, div_slash_SL2, SL_slash, SL_slash,
      SlashInvariantForm.slash_action_eqn _ _ hγ, SlashInvariantForm.slash_action_eqn _ _ hγ]
  have hΔ : Tendsto ModularForm.discriminant atImInfty (𝓝 0) :=
    ModularForm.discriminant_isZeroAtImInfty
  have hlim : Tendsto (⇑CuspForm.discriminant / ⇑F) atImInfty (𝓝 0) := by
    have := hΔ.div (w764103 a b) (sub_ne_zero.mpr hab)
    rw [zero_div] at this
    exact this
  let g : ModularForm 𝒮ℒ 0 :=
    { toFun := ⇑CuspForm.discriminant / ⇑F
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ w267011 γ
      holo' := CuspForm.discriminant.holo'.div F.holo' hF
      bdd_at_cusps' := fun {c} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [w267011 γ, IsBoundedAtImInfty, BoundedAtFilter]
        exact hlim.isBigO_one ℝ }
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const g
  have hg : Tendsto (⇑g) atImInfty (𝓝 0) := hlim
  rw [hc] at hg
  have hc0 : c = 0 := tendsto_const_nhds_iff.mp hg
  have hz := congrFun hc UpperHalfPlane.I
  rw [hc0] at hz
  change ModularForm.discriminant UpperHalfPlane.I / F UpperHalfPlane.I = 0 at hz
  rcases div_eq_zero_iff.mp hz with h | h
  · exact ModularForm.discriminant_ne_zero _ h
  · exact hF _ h

private lemma w130503 {A B p q : ℂ} (hAB : A ^ 3 ≠ 27 * B ^ 2) (hpq : p ^ 3 ≠ 27 * q ^ 2)
    (h : q ^ 2 * A ^ 3 = p ^ 3 * B ^ 2) : ∃ u : ℂ, u ≠ 0 ∧ u ^ 4 * A = p ∧ u ^ 6 * B = q := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hq : q ≠ 0 := by rintro rfl; exact hpq (by ring)
    have hA : A = 0 := by simpa [hq] using h
    have hB : B ≠ 0 := by rintro rfl; exact hAB (by simp [hA])
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (q / B) (by norm_num : 0 < 6)
    refine ⟨u, ?_, by simp [hA], by rw [hu]; field_simp⟩
    rintro rfl
    rw [zero_pow (by norm_num)] at hu
    exact div_ne_zero hq hB hu.symm
  rcases eq_or_ne q 0 with rfl | hq
  · have hB : B = 0 := by simpa [hp] using h.symm
    have hA : A ≠ 0 := by rintro rfl; exact hAB (by simp [hB])
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (p / A) (by norm_num : 0 < 4)
    refine ⟨u, ?_, by rw [hu]; field_simp, by simp [hB]⟩
    rintro rfl
    rw [zero_pow (by norm_num)] at hu
    exact div_ne_zero hp hA hu.symm
  have hA : A ≠ 0 := by
    rintro rfl
    have hB : B = 0 := by simpa [hp] using h.symm
    exact hAB (by simp [hB])
  have hB : B ≠ 0 := by
    rintro rfl
    exact hA (by simpa [hq] using h)
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (q * A / (p * B)) (by norm_num : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hu
    exact div_ne_zero (mul_ne_zero hq hA) (mul_ne_zero hp hB) hu.symm
  refine ⟨u, hu0, ?_, ?_⟩
  · rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu]
    field_simp
    linear_combination h
  · rw [show u ^ 6 = (u ^ 2) ^ 3 by ring, hu]
    field_simp
    linear_combination h

theorem w352910 : w778656 := by
  intro W hW
  have hrel := W.c_relation
  have w713276 : W.c₆ ^ 2 ≠ W.c₄ ^ 3 := by
    intro h
    apply hW
    linear_combination hrel / 1728 - h / 1728
  obtain ⟨τ, hτ⟩ := w439723 w713276
  rw [w493487] at hτ
  have hdisc : E₄ τ ^ 3 - E₆ τ ^ 2 ≠ 0 := by
    intro h
    apply ModularForm.discriminant_ne_zero τ
    rw [ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq, h, zero_div]
  have w007056 : riemannZeta 6 ≠ 0 := by
    rw [w812639]
    have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact div_ne_zero (pow_ne_zero 6 this) (by norm_num)
  have hconst := w896764
  obtain ⟨u, hu, h4, w911673⟩ := w130503 (A := 120 * riemannZeta 4 * E₄ τ)
    (B := 280 * riemannZeta 6 * E₆ τ) (p := W.c₄ / 12) (q := W.c₆ / 216)
    (by
      intro h
      apply hdisc
      have h' : (280 * riemannZeta 6) ^ 2 * (27 * (E₄ τ ^ 3 - E₆ τ ^ 2)) = 0 := by
        linear_combination h - E₄ τ ^ 3 * hconst
      have w636838 : (280 * riemannZeta 6) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (by norm_num) w007056)
      have := (mul_eq_zero.mp h').resolve_left w636838
      linear_combination this / 27)
    (by
      intro h
      apply hW
      linear_combination hrel / 1728 + h)
    (by
      linear_combination (280 * riemannZeta 6) ^ 2 / 1728 * hτ +
        W.c₆ ^ 2 / 46656 * E₄ τ ^ 3 * hconst)
  refine ⟨w863781 τ u hu, ?_⟩
  unfold w266749
  constructor
  · rw [PeriodPair.g₂, w079981 τ hu (by norm_num : 3 ≤ 4), ← h4]
    push_cast
    ring
  · rw [PeriodPair.g₃, w079981 τ hu (by norm_num : 3 ≤ 6), ← w911673]
    push_cast
    ring

end w387988
