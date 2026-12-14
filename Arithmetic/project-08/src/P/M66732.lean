module
public import P.M73945
public import P.M64149
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

namespace w387988

open w351061 PowerSeries WeierstrassCurve Filter Topology Complex
open scoped Classical MatrixGroups ModularForm

noncomputable def w358608 (j₀ : ℤ) : ℂ :=
  if j₀ = 1728 then Complex.I else Complex.exp (2 * Real.pi * Complex.I / 3)

private lemma w303053 {k : ℤ} (f : ModularForm 𝒮ℒ k) {z : ℂ} (hz : 0 < z.im) :
    AnalyticAt ℂ (fun w ↦ f (UpperHalfPlane.ofComplex w)) z :=
  DifferentiableOn.analyticAt (UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz)

private lemma w563471 {k : ℕ} (f : ModularForm 𝒮ℒ k) {a b c d : ℤ}
    (h : a * d - b * c = 1) {z : ℂ} (hz : 0 < z.im) :
    f (UpperHalfPlane.ofComplex (w295793 a b c d z)) =
      (c * z + d) ^ k * f (UpperHalfPlane.ofComplex z) := by
  let γ : SL(2, ℤ) := ⟨!![a, b; c, d], by simp [Matrix.det_fin_two_of, h]⟩
  let w : UpperHalfPlane := ⟨z, hz⟩
  have hγ : ((γ • w : UpperHalfPlane) : ℂ) = w295793 a b c d z := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [γ, w, w295793]
  have h1 : UpperHalfPlane.ofComplex (w295793 a b c d z) = γ • w := by
    rw [← hγ]; exact UpperHalfPlane.ofComplex_apply _
  have h2 : UpperHalfPlane.ofComplex z = w := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [h1, h2, ModularGroup.sl_moeb,
    SlashInvariantForm.slash_action_eqn' f (⟨γ, rfl⟩ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ) w, ← zpow_natCast]
  congr 2

private lemma w919639 (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma w731078 {h : ℂ → ℂ} {z₀ : ℂ} (hh : AnalyticAt ℂ h z₀) (h0 : h z₀ ≠ 0)
    {n : ℕ} (hn : n ≠ 0) : ∃ s : ℂ → ℂ, AnalyticAt ℂ s z₀ ∧ ∀ z, s z ^ n = h z := by
  refine ⟨fun z ↦ h z₀ ^ (n⁻¹ : ℂ) * (h z / h z₀) ^ (n⁻¹ : ℂ), ?_, fun z ↦ ?_⟩
  · refine analyticAt_const.mul ((hh.div analyticAt_const h0).cpow analyticAt_const ?_)
    simp only [Pi.div_apply, div_self h0]
    exact Complex.one_mem_slitPlane
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ hn, Complex.cpow_nat_inv_pow _ hn]
    field_simp

private lemma w352529 {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₆ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₆ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₆ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    Pi.pow_apply, smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₆ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have h4 : ModularForm.E₄ (⟨z, hz⟩ : UpperHalfPlane) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linear_combination 2 * hD)
  apply w919639 z
  rw [hz', h4, h]
  ring

private lemma w676949 {z : ℂ} (hz : 0 < z.im)
    (h : ModularForm.E₄ (UpperHalfPlane.ofComplex z) = 0) :
    deriv (fun w ↦ ModularForm.E₄ (UpperHalfPlane.ofComplex w)) z ≠ 0 := by
  intro h0
  have hD := congr_fun Derivative.normalizedDerivOfComplex_E₄ ⟨z, hz⟩
  have hz' : UpperHalfPlane.ofComplex z = ⟨z, hz⟩ := UpperHalfPlane.ofComplex_apply_of_im_pos hz
  rw [hz'] at h
  have hd : deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = 0 := h0
  simp only [Derivative.normalizedDerivOfComplex, Pi.smul_apply, Pi.sub_apply, Pi.mul_apply,
    smul_eq_mul, h] at hD
  change (2 * Real.pi * I)⁻¹ * deriv (⇑ModularForm.E₄ ∘ UpperHalfPlane.ofComplex) z = _ at hD
  rw [hd] at hD
  have w911673 : ModularForm.E₆ (⟨z, hz⟩ : UpperHalfPlane) = 0 := by linear_combination 3 * hD
  apply w919639 z
  rw [hz', w911673, h]
  ring

private lemma w280347 {g : ℂ → ℂ} {τ₀ : ℂ} (hg : AnalyticAt ℂ g τ₀)
    (hg0 : g τ₀ = 0) (hg1 : deriv g τ₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = τ₀ ∧ ∀ᶠ t in 𝓝 (0 : ℂ), g (τ t) = t := by
  have ha := hg.analyticAt_localInverse hg1
  have hl : hg.hasStrictDerivAt.localInverse _ _ _ hg1 (g τ₀) = τ₀ :=
    HasStrictFDerivAt.localInverse_apply_image ..
  have hr := HasStrictDerivAt.eventually_right_inverse hg.hasStrictDerivAt hg1
  rw [hg0] at ha hl hr
  exact ⟨_, ha, hl, hr⟩

private lemma w389069 {w507001 w130028 : ℕ} (F : ModularForm 𝒮ℒ w507001) (G : ModularForm 𝒮ℒ w130028)
    (w182318 : w507001 ≠ 0) {τ₀ : ℂ} (w242663 : 0 < τ₀.im) (hF : F (UpperHalfPlane.ofComplex τ₀) ≠ 0)
    (hG : G (UpperHalfPlane.ofComplex τ₀) = 0)
    (w417284 : deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ ≠ 0) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = τ₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ μ t ≠ 0 ∧
      μ t ^ w507001 * F (UpperHalfPlane.ofComplex (τ t)) = 6 ^ w507001 ∧
      μ t ^ w130028 * G (UpperHalfPlane.ofComplex (τ t)) = 6 ^ w130028 * t := by
  have hFa := w303053 F w242663
  have w292498 := w303053 G w242663
  obtain ⟨n, hn, hnk⟩ := w731078 hFa hF w182318
  have w143865 : n τ₀ ≠ 0 := fun h ↦ hF (by rw [← hnk τ₀, h, zero_pow w182318])
  set g : ℂ → ℂ := fun w ↦ G (UpperHalfPlane.ofComplex w) / n w ^ w130028 with w697879
  have hga : AnalyticAt ℂ g τ₀ := w292498.div (hn.pow w130028) (pow_ne_zero _ w143865)
  have hg0 : g τ₀ = 0 := by simp [g, hG]
  have hg1 : deriv g τ₀ ≠ 0 := by
    have hd : HasDerivAt g ((deriv (fun w ↦ G (UpperHalfPlane.ofComplex w)) τ₀ * n τ₀ ^ w130028 -
        G (UpperHalfPlane.ofComplex τ₀) * deriv (fun w ↦ n w ^ w130028) τ₀) / (n τ₀ ^ w130028) ^ 2) τ₀ :=
      w292498.differentiableAt.hasDerivAt.div (hn.pow w130028).differentiableAt.hasDerivAt
        (pow_ne_zero _ w143865)
    rw [hd.deriv, hG, zero_mul, sub_zero]
    exact div_ne_zero (mul_ne_zero w417284 (pow_ne_zero _ w143865)) (pow_ne_zero _ (pow_ne_zero _ w143865))
  obtain ⟨τ, w035608, w551961, w980622⟩ := w280347 hga hg0 hg1
  refine ⟨τ, fun t ↦ 6 / n (τ t), w035608,
    analyticAt_const.div (hn.comp_of_eq w035608 w551961) (by simpa [w551961] using w143865), w551961, ?_⟩
  have w242877 : ContinuousAt τ 0 := w035608.continuousAt
  have w588651 : ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im := by
    have : ContinuousAt (fun t ↦ (τ t).im) 0 := Complex.continuous_im.continuousAt.comp w242877
    exact this.eventually (lt_mem_nhds (by show 0 < (τ 0).im; rw [w551961]; exact w242663))
  have hnt : ∀ᶠ t in 𝓝 (0 : ℂ), n (τ t) ≠ 0 :=
    (hn.continuousAt.comp_of_eq w242877 w551961).eventually_ne (by simpa [w551961] using w143865)
  filter_upwards [w588651, hnt, w980622] with t ht hnt hgt
  refine ⟨ht, div_ne_zero (by norm_num) hnt, ?_, ?_⟩
  · rw [div_pow, ← hnk (τ t)]
    field_simp
  · rw [div_pow]
    conv_rhs => rw [← hgt]
    simp only [g]
    have : n (τ t) ^ w130028 ≠ 0 := pow_ne_zero _ hnt
    field_simp

private lemma w577372 (t : ℂ) :
    (w362772 1728 t).c₄ = 1296 ∧ (w362772 1728 t).c₆ = 46656 * t ∧
      (w362772 0 t).c₄ = 1296 * t ∧ (w362772 0 t).c₆ = 46656 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [w362772, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> norm_num <;> ring

theorem w598623 (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    ∃ τ μ : ℂ → ℂ, AnalyticAt ℂ τ 0 ∧ AnalyticAt ℂ μ 0 ∧ τ 0 = w358608 j₀ ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), 0 < (τ t).im ∧ w556194 (w362772 j₀ t).c₄ (w362772 j₀ t).c₆
        (UpperHalfPlane.ofComplex (τ t)) (μ t) := by
  rcases hj with rfl | rfl
  ·
    set ρ : ℂ := cexp (2 * Real.pi * I / 3) with w287924
    have w445586 : IsPrimitiveRoot ρ 3 := by
      simpa [w287924] using Complex.isPrimitiveRoot_exp 3 (by norm_num)
    have hρ : ρ ^ 2 + ρ + 1 = 0 := by
      have := w445586.geom_sum_eq_zero (by norm_num)
      simp [Finset.sum_range_succ] at this
      linear_combination this
    have w600184 : ρ ^ 3 = 1 := w445586.pow_eq_one
    have hIm : 0 < ρ.im := by
      have : (2 * Real.pi * I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * I := by push_cast; ring
      rw [w287924, this, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    have w653026 : ρ + 1 ≠ 0 := fun h ↦ by
      have h' : ρ = -1 := by linear_combination h
      rw [h'] at hρ
      norm_num at hρ
    have hR : w295793 0 (-1) 1 1 ρ = ρ := by
      rw [w295793, div_eq_iff (by push_cast; simpa using w653026)]
      push_cast
      linear_combination -hρ
    have hprim : IsPrimitiveRoot (ρ ^ 2) 3 := w445586.pow_of_coprime 2 (by norm_num)
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
      have h := w563471 (k := 4) ModularForm.E₄ (a := 0) (b := -1) (c := 1) (d := 1)
        (by norm_num) hIm
      rw [hR] at h
      have h' : (((1 : ℤ) : ℂ) * ρ + ((1 : ℤ) : ℂ)) ^ 4 = ρ ^ 2 := by
        push_cast
        rw [show 1 * ρ + 1 = -ρ ^ 2 by linear_combination hρ]
        linear_combination (ρ ^ 5 + ρ ^ 2) * w600184
      rw [h'] at h
      have : (1 - ρ ^ 2) * ModularForm.E₄ (UpperHalfPlane.ofComplex ρ) = 0 := by
        linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) (hprim.ne_one (by norm_num))
      · exact h0
    have w911673 : ModularForm.E₆ (UpperHalfPlane.ofComplex ρ) ≠ 0 := by
      intro w911673
      apply w919639 ρ
      rw [h4, w911673]
      ring
    obtain ⟨τ, μ, w035608, w373281, w551961, w000881⟩ := w389069 ModularForm.E₆ ModularForm.E₄
      (by norm_num) hIm w911673 h4 (w676949 hIm h4)
    refine ⟨τ, μ, w035608, w373281, by rw [w551961, w358608]; simp [w287924], ?_⟩
    filter_upwards [w000881] with t ⟨ht, hμ, w608075, w428733⟩
    obtain ⟨-, -, w148024, w833170⟩ := w577372 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [w148024, w428733]; norm_num
    · rw [w833170, w608075]; norm_num
  ·
    have hIm : (0 : ℝ) < I.im := by simp
    have hR : w295793 0 (-1) 1 0 I = I := by simp [w295793, Complex.div_I]
    have w911673 : ModularForm.E₆ (UpperHalfPlane.ofComplex I) = 0 := by
      have h := w563471 (k := 6) ModularForm.E₆ (a := 0) (b := -1) (c := 1) (d := 0)
        (by norm_num) hIm
      rw [hR] at h
      have w398751 : (((1 : ℤ) : ℂ) * I + ((0 : ℤ) : ℂ)) ^ 6 = -1 := by
        push_cast
        rw [show (1 * I + 0) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
        norm_num
      rw [w398751] at h
      linear_combination h / 2
    have h4 : ModularForm.E₄ (UpperHalfPlane.ofComplex I) ≠ 0 := by
      intro h4
      apply w919639 I
      rw [h4, w911673]
      ring
    obtain ⟨τ, μ, w035608, w373281, w551961, w000881⟩ := w389069 ModularForm.E₄ ModularForm.E₆
      (by norm_num) hIm h4 w911673 (w352529 hIm w911673)
    refine ⟨τ, μ, w035608, w373281, by rw [w551961, w358608]; simp, ?_⟩
    filter_upwards [w000881] with t ⟨ht, hμ, w428733, w608075⟩
    obtain ⟨w148024, w833170, -, -⟩ := w577372 t
    refine ⟨ht, hμ, ?_, ?_⟩
    · rw [w148024, w428733]; norm_num
    · rw [w833170, w608075]; norm_num

end w387988
