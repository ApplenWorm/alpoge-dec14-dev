module
public import P.M31420
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

public section

namespace w387988

open UpperHalfPlane ModularForm Complex Filter EisensteinSeries SlashInvariantForm
  SlashInvariantFormClass OnePoint
open scoped MatrixGroups Real

private noncomputable def w095966 (c : ℂ) : ModularForm 𝒮ℒ 12 :=
  ModularForm.mcast (by decide) (E₄.pow 3) - c • (CuspForm.discriminant : ModularForm 𝒮ℒ 12)

private lemma w689062 (c : ℂ) (γ : SL(2, ℤ)) (τ : ℍ) (h : w095966 c τ = 0) :
    w095966 c (γ • τ) = 0 := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ 12) (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ) (CongruenceSubgroup.Gamma 1)) 12 := CongruenceSubgroup.Gamma_one_coe_eq_SL ▸ inferInstance
  rw [slash_action_eqn_SL'' (w095966 c) (CongruenceSubgroup.mem_Gamma_one γ) τ, h, mul_zero]

private lemma w008586 (τ : ℍ) : E₄ τ - 1 =
    240 * ∑' n : ℕ, (ArithmeticFunction.sigma 3 (n + 1) : ℂ) * cexp (2 * π * Complex.I * τ) ^ (n + 1) := by
  have h := q_expansion_bernoulli (k := 4) (by norm_num) (by decide) τ
  have hb : (bernoulli 4 : ℂ) = -1 / 30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; push_cast; ring
  simp_rw [zpow_natCast] at h
  rw [show E₄ τ = E (by norm_num : 3 ≤ 4) τ from rfl, h, hb,
    tsum_pnat_eq_tsum_succ (f := fun n ↦ (ArithmeticFunction.sigma 3 n : ℂ) * cexp (2 * π * Complex.I * τ) ^ n)]
  norm_num

private lemma w301320 {f : ℕ → ℂ} (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 + f i) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  have hm := (multipliable_one_add_of_summable hf).hasProd
  have ht : Tendsto (fun s : Finset ℕ ↦ ‖∏ i ∈ s, (1 + f i) - 1‖) atTop
      (nhds ‖∏' i, (1 + f i) - 1‖) := (hm.sub tendsto_const_nhds).norm
  refine le_of_tendsto' ht fun s ↦ (s.norm_prod_one_add_sub_one_le f).trans ?_
  gcongr
  exact hf.sum_le_tsum s (fun i _ ↦ norm_nonneg _)

private lemma w074628 (τ : ℍ) : ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-2 * π * τ.im) := by
  rw [Complex.norm_exp]; congr 1; simp [UpperHalfPlane.coe_im]

private lemma w151733 (τ : ℍ) (h : 16 * Real.exp (-2 * π * τ.im) < 1) :
    ‖E₄ τ - 1‖ ≤ 240 * (16 * Real.exp (-2 * π * τ.im) / (1 - 16 * Real.exp (-2 * π * τ.im))) := by
  set r := Real.exp (-2 * π * τ.im) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  rw [w008586, norm_mul]
  norm_num
  have hs : HasSum (fun n : ℕ ↦ (16 * r) ^ (n + 1)) (16 * r / (1 - 16 * r)) := by
    have := (hasSum_geometric_of_lt_one (by positivity) h).mul_left (16 * r)
    convert this using 1
    · ext n; ring
    · rw [div_eq_mul_inv]
  refine tsum_of_norm_bounded hs fun n ↦ ?_
  rw [norm_mul, norm_pow, w074628, ← hr, Complex.norm_natCast]
  have h1 : (ArithmeticFunction.sigma 3 (n + 1) : ℝ) ≤ 16 ^ (n + 1) := by
    have := ArithmeticFunction.sigma_le_pow_succ 3 (n + 1)
    have h2 : (n + 1) ^ 4 ≤ 16 ^ (n + 1) := by
      have := (Nat.lt_two_pow_self (n := n + 1)).le
      calc (n + 1) ^ 4 ≤ (2 ^ (n + 1)) ^ 4 := Nat.pow_le_pow_left this 4
        _ = 16 ^ (n + 1) := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    exact_mod_cast this.trans h2
  rw [mul_pow]
  gcongr

private lemma w407897 {f : ℕ → ℂ} (hf : Summable fun i ↦ ‖f i‖) :
    ‖∏' i, (1 - f i) - 1‖ ≤ Real.exp (∑' i, ‖f i‖) - 1 := by
  have hf' : Summable fun i ↦ ‖-f i‖ := by simpa using hf
  simpa [← sub_eq_add_neg] using w301320 hf'

private lemma w324103 (τ : ℍ) (h : Real.exp (-2 * π * τ.im) ≤ 1 / 100) :
    Real.exp (-2 * π * τ.im) / 2 ≤ ‖ModularForm.discriminant τ‖ := by
  set r := Real.exp (-2 * π * τ.im) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have w985724 : ∀ n, ‖eta_q n τ‖ = r ^ (n + 1) := by
    intro n; rw [eta_q_eq_pow, norm_pow, w074628]
  have hS : HasSum (fun n : ℕ ↦ ‖eta_q n τ‖) (r / (1 - r)) := by
    simp_rw [w985724]
    convert (hasSum_geometric_of_lt_one hr0 (by linarith)).mul_left r using 1
    · ext n; ring
    · rw [div_eq_mul_inv]
  have hP := w407897 hS.summable
  rw [hS.tsum_eq] at hP
  have hx : r / (1 - r) ≤ 1 / 99 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hx0 : 0 ≤ r / (1 - r) := div_nonneg hr0 (by linarith)
  have w354342 : Real.exp (r / (1 - r)) - 1 ≤ 2 / 99 := by
    have := Real.abs_exp_sub_one_le (x := r / (1 - r)) (by rw [abs_of_nonneg hx0]; linarith)
    rw [abs_of_nonneg hx0] at this
    linarith [le_abs_self (Real.exp (r / (1 - r)) - 1)]
  have w773064 : 97 / 99 ≤ ‖∏' n, (1 - eta_q n τ)‖ := by
    have := norm_sub_norm_le (1 : ℂ) (∏' n, (1 - eta_q n τ))
    rw [norm_sub_rev] at this
    simp only [norm_one] at this
    linarith
  have hmul : Multipliable fun n ↦ 1 - eta_q n τ := multipliable_one_sub_of_summable hS.summable
  rw [discriminant_eq_q_prod, hmul.tprod_pow, norm_mul, norm_pow]
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = r := by
    rw [Function.Periodic.qParam, Complex.ofReal_one, div_one, w074628]
  rw [hq]
  have w777271 : (1 : ℝ) / 2 ≤ ‖∏' n, (1 - eta_q n τ)‖ ^ 24 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) w773064 24)
  nlinarith

private lemma w486938 {c₄ c₆ e₄ e₆ : ℂ} (hD : c₄ ^ 3 ≠ c₆ ^ 2) (he : e₄ ^ 3 ≠ e₆ ^ 2)
    (hK : e₄ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * e₆ ^ 2) : ∃ μ : ℂ, μ ≠ 0 ∧ c₄ = μ ^ 4 * e₄ ∧ c₆ = μ ^ 6 * e₆ := by
  by_cases h4 : c₄ = 0
  · subst h4
    have w911673 : c₆ ≠ 0 := by rintro rfl; simp at hD
    have w908112 : e₄ = 0 := by simpa [w911673] using hK
    have w439291 : e₆ ≠ 0 := by rintro rfl; simp [w908112] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ / e₆) (by norm_num : 0 < 6)
    refine ⟨μ, ?_, by simp [w908112], by rw [hμ]; field_simp⟩
    rintro rfl; exact div_ne_zero w911673 w439291 (by simpa using hμ.symm)
  by_cases w911673 : c₆ = 0
  · subst w911673
    have w439291 : e₆ = 0 := by simpa [h4] using hK.symm
    have w908112 : e₄ ≠ 0 := by rintro rfl; simp [w439291] at he
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₄ / e₄) (by norm_num : 0 < 4)
    refine ⟨μ, ?_, by rw [hμ]; field_simp, by simp [w439291]⟩
    rintro rfl; exact div_ne_zero h4 w908112 (by simpa using hμ.symm)
  have w908112 : e₄ ≠ 0 := by
    rintro rfl
    have : e₆ = 0 := by simpa [h4] using hK.symm
    simp [this] at he
  have w439291 : e₆ ≠ 0 := by
    rintro rfl
    have : e₄ = 0 := by simpa [w911673] using hK
    simp [this] at w908112
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (c₆ * e₄ / (c₄ * e₆)) (by norm_num : 0 < 2)
  refine ⟨μ, ?_, ?_, ?_⟩
  · rintro rfl
    exact div_ne_zero (mul_ne_zero w911673 w908112) (mul_ne_zero h4 w439291) (by simpa using hμ.symm)
  · rw [show μ ^ 4 = (μ ^ 2) ^ 2 by ring, hμ, eq_comm, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 (mul_ne_zero h4 w439291))]
    linear_combination hK
  · rw [show μ ^ 6 = (μ ^ 2) ^ 3 by ring, hμ, eq_comm, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 3 (mul_ne_zero h4 w439291))]
    linear_combination c₆ * e₆ * hK

private lemma w903296 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : Real.exp (-2 * π * τ.im) ≤ 1 / 100 := by
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hy : (0.85 : ℝ) ≤ τ.im := by nlinarith [τ.im_pos]
  have h5 : -2 * π * τ.im ≤ -5 := by nlinarith [Real.pi_gt_three]
  have he : (100 : ℝ) ≤ Real.exp 5 := by
    have : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := Real.exp_one_gt_d9
    nlinarith [pow_le_pow_left₀ (by norm_num) this.le 5]
  calc Real.exp (-2 * π * τ.im) ≤ Real.exp (-5) := Real.exp_le_exp.mpr h5
    _ = (Real.exp 5)⁻¹ := Real.exp_neg 5
    _ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) he

private lemma w513684 {τ : ℍ} (hy : 2 ≤ τ.im) : Real.exp (-2 * π * τ.im) ≤ 1 / 100000 := by
  have h5 : -2 * π * τ.im ≤ -12 := by nlinarith [Real.pi_gt_three]
  have he : (100000 : ℝ) ≤ Real.exp 12 := by
    have : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have := Real.exp_one_gt_d9
    nlinarith [pow_le_pow_left₀ (by norm_num) this.le 12]
  calc Real.exp (-2 * π * τ.im) ≤ Real.exp (-12) := Real.exp_le_exp.mpr h5
    _ = (Real.exp 12)⁻¹ := Real.exp_neg 12
    _ ≤ 1 / 100000 := by rw [one_div]; exact inv_anti₀ (by norm_num) he

private lemma w484031 {τ : ℍ} (hy : τ.im < 2) : 1 / 3 ^ 13 ≤ Real.exp (-2 * π * τ.im) := by
  have h5 : -13 ≤ -2 * π * τ.im := by nlinarith [Real.pi_lt_d2, τ.im_pos]
  have he : Real.exp 13 ≤ 3 ^ 13 := by
    have : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) 13
  calc 1 / 3 ^ 13 ≤ (Real.exp 13)⁻¹ := by rw [one_div]; exact inv_anti₀ (Real.exp_pos 13) he
    _ = Real.exp (-13) := (Real.exp_neg 13).symm
    _ ≤ Real.exp (-2 * π * τ.im) := Real.exp_le_exp.mpr h5

private lemma w178623 (c : ℂ) (τ : ℍ) : w095966 c τ = E₄ τ ^ 3 - c * ModularForm.discriminant τ := by
  simp [w095966]
  rfl

private lemma w979488 (c : ℂ) : ∃ τ : ℍ, w095966 c τ = 0 := by
  by_contra! h
  have w267011 : ∀ γ : SL(2, ℤ), (⇑CuspForm.discriminant / ⇑(w095966 c)) ∣[(0:ℤ)] γ =
      ⇑CuspForm.discriminant / ⇑(w095966 c) := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    have := div_slash_SL2 12 12 γ (⇑CuspForm.discriminant) (⇑(w095966 c))
    rw [sub_self] at this
    rw [this, SL_slash, SL_slash, slash_action_eqn _ _ hγ, slash_action_eqn _ _ hγ]
  have h1 : Tendsto (fun τ => ModularForm.discriminant τ) atImInfty (nhds 0) :=
    discriminant_isZeroAtImInfty
  have h2 : Tendsto (fun τ : ℍ => w095966 c τ) atImInfty (nhds 1) := by
    simp_rw [w178623]
    have := ((tendsto_E_atImInfty (k := 4)).pow 3).sub (h1.const_mul c)
    simpa using this
  have hlim : Tendsto (⇑CuspForm.discriminant / ⇑(w095966 c)) atImInfty (nhds 0) := by
    simpa using h1.div h2 one_ne_zero
  let g : ModularForm 𝒮ℒ 0 :=
    { toFun := ⇑CuspForm.discriminant / ⇑(w095966 c)
      slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ w267011 γ
      holo' := CuspForm.discriminant.holo'.div (w095966 c).holo' h
      bdd_at_cusps' := fun {c'} hc ↦ by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        rw [w267011 γ]
        exact hlim.isBigO_one ℝ }
  obtain ⟨a, ha⟩ := ModularFormClass.levelOne_weight_zero_const g
  have hg : (⇑g : ℍ → ℂ) = ⇑CuspForm.discriminant / ⇑(w095966 c) := rfl
  have ha0 : a = 0 := by
    rw [← hg, ha] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  have := congrFun ha UpperHalfPlane.I
  rw [hg, ha0] at this
  exact div_ne_zero (discriminant_ne_zero _) (h _) this

theorem w532868 : w726007 := by
  intro c₄ c₆ hD
  set j := 1728 * c₄ ^ 3 / (c₄ ^ 3 - c₆ ^ 2) with hj
  obtain ⟨τ₀, h₀⟩ := w979488 j
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ₀
  have hτ := w689062 j γ τ₀ h₀
  set τ := γ • τ₀
  rw [w178623, sub_eq_zero] at hτ
  have hΔ : (1728 : ℂ) * ModularForm.discriminant τ = E₄ τ ^ 3 - E₆ τ ^ 2 := by
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]; ring
  have hd : ModularForm.discriminant τ ≠ 0 := discriminant_ne_zero τ
  have hD' : c₄ ^ 3 - c₆ ^ 2 ≠ 0 := sub_ne_zero.mpr hD
  have hK : E₄ τ ^ 3 * c₆ ^ 2 = c₄ ^ 3 * E₆ τ ^ 2 := by
    have : E₄ τ ^ 3 * (c₄ ^ 3 - c₆ ^ 2) = 1728 * c₄ ^ 3 * ModularForm.discriminant τ := by
      rw [hτ, hj]; field_simp
    linear_combination (-1) * this - c₄ ^ 3 * hΔ
  have he : E₄ τ ^ 3 ≠ E₆ τ ^ 2 := by
    intro h; apply hd; have : (1728 : ℂ) * ModularForm.discriminant τ = 0 := by rw [hΔ, h, sub_self]
    simpa using this
  obtain ⟨μ, hμ0, h4, w911673⟩ := w486938 hD he hK
  refine ⟨τ, μ, hγ, ⟨hμ0, h4, w911673⟩, ?_, ?_⟩
  · set r := Real.exp (-2 * π * τ.im) with hr
    have w267994 := w903296 hγ
    have hr0 : 0 < r := Real.exp_pos _
    have w627551 : ‖c₄‖ ^ 3 ≤ max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) := le_max_left _ _
    have w022956 : ‖c₆‖ ^ 2 ≤ max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) := le_max_right _ _
    have w646646 : 0 ≤ max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) := le_trans (by positivity) w627551
    have hm0 : 0 ≤ ‖μ‖ ^ 12 := by positivity
    have w300638 : ‖c₄‖ ^ 3 = ‖μ‖ ^ 12 * ‖E₄ τ‖ ^ 3 := by rw [h4, norm_mul, norm_pow]; ring
    have w547519 : ‖μ‖ ^ 12 * (1728 * ‖ModularForm.discriminant τ‖) = ‖c₄ ^ 3 - c₆ ^ 2‖ := by
      have : c₄ ^ 3 - c₆ ^ 2 = μ ^ 12 * (1728 * ModularForm.discriminant τ) := by
        rw [h4, w911673, hΔ]; ring
      rw [this, norm_mul, norm_pow, norm_mul]; norm_num
    have w348618 : ‖c₄ ^ 3 - c₆ ^ 2‖ ≤ 2 * max (‖c₄‖ ^ 3) (‖c₆‖ ^ 2) := by
      calc _ ≤ ‖c₄ ^ 3‖ + ‖c₆ ^ 2‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_pow, norm_pow]; linarith
    by_cases hy : 2 ≤ τ.im
    · have w578864 := w513684 hy
      have hE := w151733 τ (by linarith)
      have hq : 16 * r / (1 - 16 * r) ≤ 1 / 480 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have w370334 : 1 / 2 ≤ ‖E₄ τ‖ := by
        have := norm_sub_norm_le (1 : ℂ) (E₄ τ)
        rw [norm_sub_rev, norm_one] at this
        linarith
      have w376869 : 1 / 8 ≤ ‖E₄ τ‖ ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) w370334 3
        norm_num at this ⊢; linarith
      have := mul_le_mul_of_nonneg_left w376869 hm0
      nlinarith
    · replace hy := not_le.mp hy
      have w800715 := w484031 hy
      have w875529 := w324103 τ w267994
      have w427730 : 1 / (2 * 3 ^ 13) ≤ ‖ModularForm.discriminant τ‖ := by
        rw [← hr] at w875529
        calc (1 : ℝ) / (2 * 3 ^ 13) = (1 / 3 ^ 13) / 2 := by ring
          _ ≤ r / 2 := by linarith
          _ ≤ _ := w875529
      have := mul_le_mul_of_nonneg_left w427730 hm0
      nlinarith
  · set r := Real.exp (-2 * π * τ.im) with hr
    have w267994 := w903296 hγ
    have hr0 : 0 < r := Real.exp_pos _
    have hE := w151733 τ (by linarith)
    have hq : 16 * r / (1 - 16 * r) ≤ 46 / 240 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have w370334 : ‖E₄ τ‖ ≤ 47 := by
      have := norm_le_norm_sub_add (E₄ τ) 1
      rw [norm_one] at this
      linarith
    have w875529 := w324103 τ w267994
    have hjn : ‖j‖ * ‖ModularForm.discriminant τ‖ = ‖E₄ τ‖ ^ 3 := by
      rw [← norm_mul, ← norm_pow, hτ]
    have w061180 : ‖j‖ * (r / 2) ≤ 47 ^ 3 := by
      calc ‖j‖ * (r / 2) ≤ ‖j‖ * ‖ModularForm.discriminant τ‖ :=
            mul_le_mul_of_nonneg_left w875529 (norm_nonneg _)
        _ = ‖E₄ τ‖ ^ 3 := hjn
        _ ≤ 47 ^ 3 := pow_le_pow_left₀ (norm_nonneg _) w370334 3
    have w227885 : r * Real.exp (2 * π * τ.im) = 1 := by
      rw [hr, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hy0 := τ.im_pos
    have h7 : Real.exp (2 * π * τ.im) ≤ Real.exp (7 * τ.im) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_lt_d2])
    have h13 : (2 * 47 ^ 3 : ℝ) ≤ Real.exp 100 := by
      have : Real.exp 13 = Real.exp 1 ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 := Real.exp_one_gt_d9
      have h2 := pow_le_pow_left₀ (by norm_num) h1.le 13
      have h3 : Real.exp 13 ≤ Real.exp 100 := Real.exp_le_exp.mpr (by norm_num)
      nlinarith
    have hj2 : ‖j‖ ≤ Real.exp 100 * Real.exp (7 * τ.im) := by
      have e0 : 0 < Real.exp (2 * π * τ.im) := Real.exp_pos _
      have : ‖j‖ = ‖j‖ * (r / 2) * (2 * Real.exp (2 * π * τ.im)) := by
        linear_combination (-‖j‖) * w227885
      rw [this]
      calc ‖j‖ * (r / 2) * (2 * Real.exp (2 * π * τ.im)) ≤ 47 ^ 3 * (2 * Real.exp (2 * π * τ.im)) :=
            mul_le_mul_of_nonneg_right w061180 (by positivity)
        _ = (2 * 47 ^ 3) * Real.exp (2 * π * τ.im) := by ring
        _ ≤ Real.exp 100 * Real.exp (7 * τ.im) :=
            mul_le_mul h13 h7 (by positivity) (Real.exp_pos _).le
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
    refine max_le (Real.one_le_exp (by positivity)) ?_
    rw [add_comm, Real.exp_add]
    exact hj2

end w387988
