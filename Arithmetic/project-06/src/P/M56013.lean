module

public import P.M47348
public import P.M57704
public import P.M38459
public import P.M36975
import P.M22939

@[expose] public section

namespace w461327.E
open w387988 hiding w708722 w778826 w205162 w603106 w687274 w693188 w070543 w177813 w025190
  w520912 w189312 w274780 w378477 w806003 w793129 w335448 w121813 w699184

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold Modular

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : w708722 p}
  {F : v167553 p → w892617 p → ℍ → ℂ} {ψ : v167553 p}

private lemma w197110 (g : SL(2, ℤ)) : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := ((Int.castRingHom (ZMod p)).map_det g.1).symm
  simpa using h

private lemma w052373 (g : SL(2, ℤ)) (hψ : ψ.w231743 t) :
    (g.1.map ((↑) : ℤ → ZMod p) * ψ).w231743 t := by
  exact hψ.v276258 g

private lemma w079976 (hψ : ψ.w231743 t) : ψ.v142131.w231743 t := by
  exact hψ.v179057

omit [Fact p.Prime] in
private lemma w241129 (τ : ℍ) : ‖qParam p τ‖ = Real.exp (-2 * π * τ.im / p) := by
  rw [norm_qParam, coe_im]

private lemma w609548 (c : w708722 p) (ψ : v167553 p) (m₀ : ℕ) {τ₁ τ₂ : ℍ}
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    w603106 c ψ m₀ τ₁ τ₂ ≠ 0 := by
  unfold w603106
  refine Finset.prod_ne_zero_iff.mpr fun a ha => Finset.prod_ne_zero_iff.mpr fun d hd =>
    Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (sub_ne_zero.mpr fun heq => ?_)
  have hn := congrArg norm heq
  rw [norm_mul, norm_pow, norm_pow, ZMod.stdAddChar_apply, Circle.norm_coe, one_mul,
    w241129, w241129, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Real.exp_eq_exp] at hn
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hd₁, hd₂⟩ := Finset.mem_Icc.mp hd
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  apply h a d ha₁ ha₂ hd₁ hd₂
  field_simp at hn
  nlinarith [Real.pi_pos]

private lemma w531783 (c : w708722 p) (ψ : v167553 p) (m₀ N₀ : ℕ) {τ₁ τ₂ : ℍ}
    (hj : w949631 τ₁ ≠ w949631 τ₂)
    (h : ∀ a d : ℕ, 1 ≤ a → a ≤ m₀ → 1 ≤ d → d ≤ m₀ → (d : ℝ) * τ₂.im ≠ a * τ₁.im) :
    w189312 c ψ m₀ N₀ τ₁ τ₂ ≠ 0 := by
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : w177813 c ψ m₀ τ₁ τ₂ ≠ 0 := by
    unfold w177813
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (zpow_ne_zero _ (qParam_ne_zero _))
      (zpow_ne_zero _ (qParam_ne_zero _))) (w609548 c ψ m₀ h)) (Complex.exp_ne_zero _)
  unfold w189312
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hS))
    (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp) (w881433 _ _))
      (mul_ne_zero (pow_ne_zero _ hp) (w881433 _ _))))
    (zpow_ne_zero _ (sub_ne_zero.mpr hj))

private lemma w410176 {τ : ℍ} (w795422 : |τ.re| < 1 / 2) (w588651 : 1 < τ.im) : τ ∈ 𝒟ᵒ := by
  refine ⟨?_, w795422⟩
  rw [Complex.normSq_apply]
  have h0 : (τ : ℂ).im = τ.im := rfl
  rw [h0]
  nlinarith [mul_self_nonneg (τ : ℂ).re]

private lemma w443033 {w τ : ℍ} (hw : w ∈ 𝒟) (hτ : τ ∈ 𝒟ᵒ) (w588651 : w.im < τ.im) :
    w949631 w ≠ w949631 τ := by
  intro h
  obtain ⟨g, hg⟩ := w972590 h.symm
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ (hg ▸ hw) with rfl | rfl
  · rw [one_smul] at hg
    rw [hg] at w588651
    exact lt_irrefl _ w588651
  · rw [ModularGroup.SL_neg_smul, one_smul] at hg
    rw [hg] at w588651
    exact lt_irrefl _ w588651

private lemma w679225 {z : ℂ} {M : ℝ} (h : dist z ((M + 1 : ℝ) * Complex.I) < 1 / 4) :
    |z.re| < 1 / 2 ∧ M < z.im := by
  rw [dist_eq_norm] at h
  have h1 := (Complex.abs_re_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  have h2 := (Complex.abs_im_le_norm (z - (M + 1 : ℝ) * Complex.I)).trans_lt h
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im] at h1 h2
  rw [abs_lt] at h1 h2
  constructor
  · rw [abs_lt]
    constructor <;> linarith
  · linarith

private lemma w345043 {f g : ℍ → ℂ}
    (hf : DifferentiableOn ℂ (fun z => f (ofComplex z)) {z | 0 < z.im})
    (hg : DifferentiableOn ℂ (fun z => g (ofComplex z)) {z | 0 < z.im}) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ τ : ℍ, |τ.re| < 1 / 2 → M < τ.im → f τ = g τ) (τ : ℍ) : f τ = g τ := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hz₀ : ((M + 1 : ℝ) * Complex.I) ∈ {z : ℂ | 0 < z.im} := by
    simp only [Set.mem_ofPred_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linarith
  have w000881 : (fun z => f (ofComplex z)) =ᶠ[nhds ((M + 1 : ℝ) * Complex.I)]
      (fun z => g (ofComplex z)) := by
    filter_upwards [Metric.ball_mem_nhds ((M + 1 : ℝ) * Complex.I) (by norm_num : (0 : ℝ) < 1 / 4)]
      with z hz
    obtain ⟨w795422, w588651⟩ := w679225 hz
    have w333658 : 0 < z.im := by linarith
    rw [ofComplex_apply_of_im_pos w333658]
    exact h _ w795422 w588651
  have heq := (hf.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hg.analyticOnNhd hU)
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ w000881
  have h' := heq (show (τ : ℂ) ∈ {z : ℂ | 0 < z.im} from τ.im_pos)
  simpa only [ofComplex_apply] using h'

private def w252347 (p : ℕ) : SL(2, ℤ) :=
  ⟨!![1, 0; (p : ℤ), 1], by simp [det_fin_two]⟩

private lemma w124132 : (w252347 p).1.map ((↑) : ℤ → ZMod p) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w252347]

private lemma w375032 (τ : ℍ) (h : 1 < τ.im) :
    (w252347 p • τ).im < τ.im := by
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply]
  simp only [w252347, Fin.isValue, of_apply, cons_val', cons_val_zero, cons_val_fin_one,
    cons_val_one, Int.cast_natCast, Int.cast_one, Complex.normSq_apply, Complex.add_re,
    Complex.mul_re, Complex.natCast_re, coe_re, Complex.natCast_im, coe_im, zero_mul, sub_zero,
    Complex.one_re, Complex.add_im, Complex.mul_im, add_zero, Complex.one_im]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h2 : τ.im * τ.im ≤ p * τ.im * (p * τ.im) := by
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul hp1 hp1 zero_le_one (by linarith))
      (mul_pos τ.im_pos τ.im_pos).le]
  have hD : 1 < (p * τ.re + 1) * (p * τ.re + 1) + p * τ.im * (p * τ.im) := by
    nlinarith [mul_self_nonneg ((p : ℝ) * τ.re + 1)]
  rw [div_lt_iff₀ (by linarith)]
  nlinarith

private lemma w783967 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (ht : t ≠ 0) (hψ : ψ.w231743 t) (g : SL(2, ℤ)) {A r n : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → w012249 p} {m : v167553 p → Fin r → Fin r → w012249 p}
    {R : v167553 p → ℍ → ℍ → ℂ} (hn : 0 < n) (hb : ∀ i, w935909 p A (b i) fun k => β i k)
    (hR : ∀ (ψ : v167553 p) τ₁ τ₂, ψ.w231743 t → n * R ψ τ₁ τ₂ = ∑ i, ∑ i', m ψ i i' * b i τ₁ * b i' τ₂)
    (w535100 : ∀ ψ : v167553 p, ψ.w231743 t → ∃ C : ℝ, ∀ τ₁ τ₂ : ℍ, C < τ₁.im * τ₂.im →
      w949631 τ₁ ≠ w949631 τ₂ → R ψ τ₁ τ₂ = w189312 c ψ m₀ N₀ τ₁ τ₂) :
    w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = w274780 c ψ m₀ N₀ := by
  have w143865 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have w897961 : ∀ (φ : v167553 p) τ₁ τ₂, φ.w231743 t →
      R φ τ₁ τ₂ = (n : ℂ)⁻¹ * ∑ i, ∑ i', (m φ i i' : ℂ) * b i τ₁ * b i' τ₂ := by
    intro φ τ₁ τ₂ hφ
    rw [← hR φ τ₁ τ₂ hφ, inv_mul_cancel_left₀ w143865]
  have w619306 : ∀ i, DifferentiableOn ℂ (fun z => b i (ofComplex z)) {z | 0 < z.im} :=
    fun i => mdifferentiable_iff.mp (hb i).1
  have hL : ∀ φ : v167553 p, φ.w231743 t → ∀ τ₂,
      DifferentiableOn ℂ (fun z => R φ (ofComplex z) τ₂) {z | 0 < z.im} := by
    intro φ hφ τ₂
    simp_rw [w897961 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => ((w619306 i).const_mul _).mul_const _) _
  have w307251 : ∀ φ : v167553 p, φ.w231743 t → ∀ τ₁,
      DifferentiableOn ℂ (fun z => R φ τ₁ (ofComplex z)) {z | 0 < z.im} := by
    intro φ hφ τ₁
    simp_rw [w897961 _ _ _ hφ]
    exact DifferentiableOn.const_mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun i' _ => (w619306 i').const_mul _) _
  have hinv : ∀ φ : v167553 p, φ.w231743 t → ∀ τ₁ τ₂, R φ (w252347 p • τ₁) τ₂ = R φ τ₁ τ₂ := by
    intro φ hφ τ₁
    obtain ⟨C, hC⟩ := w535100 φ hφ
    obtain ⟨Y, hY⟩ := H.w630554 ht (w079976 hφ) (w252347 p) τ₁
    obtain ⟨h', hw⟩ := ModularGroup.exists_smul_mem_fd τ₁
    refine w345043 (w307251 φ hφ _) (w307251 φ hφ τ₁)
      (M := max (max Y 1) (max (|C| / τ₁.im) (max (|C| / (w252347 p • τ₁).im)
        (h' • τ₁).im))) (le_max_of_le_left (le_max_of_le_right zero_le_one)) ?_
    intro τ₂ w795422 w588651
    simp only [max_lt_iff] at w588651
    obtain ⟨⟨hY', h1⟩, w821773, w221389, hw'⟩ := w588651
    have hj : w949631 τ₁ ≠ w949631 τ₂ := by
      rw [← w340991 h' τ₁]
      exact w443033 hw (w410176 w795422 h1) hw'
    have w931173 : w949631 (w252347 p • τ₁) ≠ w949631 τ₂ := by
      rw [w340991]
      exact hj
    have w863140 : C < τ₁.im * τ₂.im := by
      have := (div_lt_iff₀ τ₁.im_pos).mp w821773
      nlinarith [le_abs_self C]
    have w991088 : C < (w252347 p • τ₁).im * τ₂.im := by
      have := (div_lt_iff₀ (w252347 p • τ₁).im_pos).mp w221389
      nlinarith [le_abs_self C]
    have e := hY τ₂ hY'
    rw [w124132, v167553.v403630, sub_self, zpow_zero, one_mul] at e
    rw [hC _ _ w991088 w931173, hC _ _ w863140 hj, H.w319988 hF hφ _ τ₂, H.w319988 hF hφ τ₁ τ₂, e]
  rw [← sub_eq_zero]
  by_contra hk
  set K := w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ - w274780 c ψ m₀ N₀ with hK
  have w233456 := w052373 g hψ
  let τ₂ : ℍ := UpperHalfPlane.mk (2 * Complex.I) (by simp)
  have w223476 : τ₂.im = 2 := by
    change (2 * Complex.I).im = 2
    simp
  have hτ₂ : τ₂ ∈ 𝒟ᵒ := by
    refine w410176 ?_ (by rw [w223476]; norm_num)
    change |(2 * Complex.I).re| < 1 / 2
    norm_num
  obtain ⟨C₁, hC₁⟩ := w535100 ψ hψ
  obtain ⟨C₂, hC₂⟩ := w535100 _ w233456
  obtain ⟨Y, hY⟩ := H.w630554 ht hψ g τ₂
  have hm₀ : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  set M : ℝ := max (max Y (2 * (m₀ + 1) + 2)) (max (|C₁| / 2) (|C₂| / (g • τ₂).im)) with hM
  have w646646 : 0 ≤ M := le_max_of_le_left (le_max_of_le_right (by linarith))
  have w926297 : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im → w949631 τ₁ ≠ w949631 τ₂ ∧
      C₁ < τ₁.im * τ₂.im ∧ C₂ < τ₁.im * (g • τ₂).im ∧ Y < τ₁.im ∧ 2 * (m₀ + 1) + 2 < τ₁.im := by
    intro τ₁ w795422 w588651
    simp only [hM, max_lt_iff] at w588651
    obtain ⟨⟨hY', w619423⟩, hc1, w009678⟩ := w588651
    refine ⟨Ne.symm (w443033 (ModularGroup.fdo_subset_fd hτ₂)
      (w410176 w795422 (by linarith)) (by rw [w223476]; linarith)), ?_, ?_, hY', w619423⟩
    · rw [w223476]
      have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hc1
      nlinarith [le_abs_self C₁]
    · have := (div_lt_iff₀ (g • τ₂).im_pos).mp w009678
      nlinarith [le_abs_self C₂]
  have hreg : ∀ τ₁ : ℍ, |τ₁.re| < 1 / 2 → M < τ₁.im →
      R (g.1.map ((↑) : ℤ → ZMod p) * ψ) τ₁ (g • τ₂) = qParam p τ₁ ^ K * R ψ τ₁ τ₂ := by
    intro τ₁ w795422 w588651
    obtain ⟨hj, hc1, w009678, hY', -⟩ := w926297 τ₁ w795422 w588651
    have w940972 : w949631 τ₁ ≠ w949631 (g • τ₂) := by
      rw [w340991]
      exact hj
    rw [hC₂ _ _ w009678 w940972, hC₁ _ _ hc1 hj, hY τ₁ hY']
  have hq : DifferentiableOn ℂ (fun z => qParam p (ofComplex z : ℂ) ^ K * R ψ (ofComplex z) τ₂)
      {z | 0 < z.im} := by
    refine DifferentiableOn.mul ?_ (hL ψ hψ τ₂)
    refine DifferentiableOn.congr (f := fun z => qParam p z ^ K) ?_ ?_
    · intro z _
      exact ((differentiable_qParam z).zpow (Or.inl (qParam_ne_zero z))).differentiableWithinAt
    · intro z hz
      simp only [ofComplex_apply_of_im_pos hz]
  have w264725 := w345043 (hL _ w233456 (g • τ₂)) hq w646646 hreg
  let τ₀ : ℍ := UpperHalfPlane.mk ((M + 3 : ℝ) * Complex.I) (by simp; linarith)
  have w731703 : τ₀.im = M + 3 := by
    change (((M + 3 : ℝ) : ℂ) * Complex.I).im = M + 3
    simp
  have w344879 : |τ₀.re| < 1 / 2 := by
    change |(((M + 3 : ℝ) : ℂ) * Complex.I).re| < 1 / 2
    simp
  obtain ⟨w095346, hc₀, -, -, w951142⟩ := w926297 τ₀ w344879 (by rw [w731703]; linarith)
  have e₁ := w264725 (w252347 p • τ₀)
  rw [hinv _ w233456, hinv _ hψ, hreg τ₀ w344879 (by rw [w731703]; linarith)] at e₁
  have w713276 : R ψ τ₀ τ₂ ≠ 0 := by
    rw [hC₁ _ _ hc₀ w095346]
    refine w531783 c ψ m₀ N₀ w095346 fun a d ha₁ _ _ hd₂ heq => ?_
    rw [w223476] at heq
    have ha : (1 : ℝ) ≤ a := by exact_mod_cast ha₁
    have hd : (d : ℝ) ≤ m₀ := by exact_mod_cast hd₂
    nlinarith [τ₀.im_pos]
  have w221290 := congrArg norm (mul_right_cancel₀ w713276 e₁)
  rw [norm_zpow, norm_zpow, w241129, w241129,
    zpow_left_inj₀ (Real.exp_pos _).le (Real.exp_pos _).le hk, Real.exp_eq_exp] at w221290
  have hlt := w375032 (p := p) τ₀ (by rw [w731703]; linarith)
  have hp' : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  field_simp at w221290
  nlinarith [mul_lt_mul_of_pos_left hlt Real.pi_pos]

theorem w778826.w337006 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.w231743 t) (g : SL(2, ℤ)) :
    w274780 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ = w274780 c ψ m₀ N₀ := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : ℕ, ∀ x : v167553 p × Fin 2, (w378477 x.2 c x.1 m₀ N₀).toNat ≤ A :=
    ⟨Finset.univ.sup fun x : v167553 p × Fin 2 => (w378477 x.2 c x.1 m₀ N₀).toNat,
      fun x => Finset.le_sup (f := fun x : v167553 p × Fin 2 => (w378477 x.2 c x.1 m₀ N₀).toNat)
        (Finset.mem_univ x)⟩
  have hA' : ∀ φ : v167553 p, φ.w231743 t → ∀ k, w378477 k c φ m₀ N₀ ≤ A := fun φ _ k =>
    (Int.self_le_toNat _).trans (Nat.cast_le.mpr (hA (φ, k)))
  obtain ⟨r, b, β, n, m, R, hn, hb, hR, w535100⟩ := H.w354140 hF hp ht hA'
  exact w783967 hF H ht hψ g hn hb hR w535100

theorem w778826.w764134 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.w231743 t) (g : SL(2, ℤ)) (τ₂ : ℍ) :
    ∃ Y : ℝ, ∀ τ₁ : ℍ, Y < τ₁.im →
      w189312 c (g.1.map ((↑) : ℤ → ZMod p) * ψ) m₀ N₀ τ₁ (g • τ₂) = w189312 c ψ m₀ N₀ τ₁ τ₂ := by
  obtain ⟨Y, hY⟩ := H.w630554 ht hψ g τ₂
  refine ⟨Y, fun τ₁ hτ₁ => ?_⟩
  rw [hY τ₁ hτ₁, H.w337006 hF hp ht hψ g, sub_self, zpow_zero, one_mul]

theorem w778826.w378726 (hF : w286646) (H : w778826 t N₀ m₀ c F)
    (hp : 37 ≤ p) (ht : t ≠ 0) (hψ : ψ.w231743 t) (g : SL(2, ℤ)) (τ₁ : ℍ) :
    ∃ Y : ℝ, ∀ τ₂ : ℍ, Y < τ₂.im →
      w189312 c ψ m₀ N₀ (g • τ₁) τ₂ = w189312 c (ψ * g.1.map ((↑) : ℤ → ZMod p)) m₀ N₀ τ₁ τ₂ := by
  have w994228 : (ψ * g.1.map ((↑) : ℤ → ZMod p)).w231743 t := by
    exact hψ.right (by simp [w197110])
  have hadj : g.1.map ((↑) : ℤ → ZMod p) * (ψ * g.1.map ((↑) : ℤ → ZMod p)).v142131 =
      ψ.v142131 := by
    rw [v167553.v863064, v167553.w948840, mul_adjugate, w197110, one_smul, v167553.v403630]
  obtain ⟨Y, hY⟩ := H.w764134 hF hp ht (w079976 w994228) g τ₁
  refine ⟨Y, fun τ₂ hτ₂ => ?_⟩
  have h := hY τ₂ hτ₂
  rw [hadj] at h
  rw [H.w319988 hF hψ, h, ← H.w319988 hF w994228]

end w461327.E
