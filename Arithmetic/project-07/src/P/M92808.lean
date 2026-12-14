module

public import P.M82155
public import P.M26652
public import P.M28899
public import P.M21290
public import P.M52973
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace w243448

private lemma w637159 : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * w695924 τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := w054570
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have w967578 : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg w967578 hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have w588651 : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, w588651, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log w967578]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def w532611 (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma w334919 (x : ℕ × ℕ × ℕ) : ‖w532611 x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def w725331 (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def v075329 (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (w725331 m x - m) * J (t ^ m) -
    (w532611 x)⁻¹ * t ^ (w725331 m x - x.1 ^ 2) * J (w532611 x * t ^ (x.1 ^ 2))

private lemma w662149 {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma w009170 {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) (τ : ℍ) :
    qParam 1 (w476284 x τ : ℂ) = w532611 x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨w437290, hm0, -⟩ := w231995.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← w437290, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← w437290, Nat.cast_eq_zero.1 h, mul_zero])
  rw [w038588 hx, w532611, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← w437290]
  push_cast
  field_simp
  ring

private lemma w408381 {J : ℂ → ℂ} (w513829 : ∀ τ : ℍ, qParam 1 τ * w695924 τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) (τ : ℍ) :
    v075329 J m x (qParam m τ) =
      qParam m τ ^ w725331 m x * (w695924 τ - w695924 (w476284 x τ)) := by
  have hw : w532611 x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (w725331 m x - m) * qParam m τ ^ m = qParam m τ ^ w725331 m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (w725331 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ w725331 m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [v075329, ← w662149 hm τ, ← w009170 hx τ, ← w513829 τ,
    ← w513829 (w476284 x τ), w662149 hm τ, w009170 hx τ]
  calc _ = (qParam m τ ^ (w725331 m x - m) * qParam m τ ^ m) * w695924 τ -
        ((w532611 x)⁻¹ * w532611 x) *
          (qParam m τ ^ (w725331 m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            w695924 (w476284 x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma w977358 {J : ℂ → ℂ} (w513829 : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) :
    DifferentiableOn ℂ (v075329 J m x) (ball 0 1) := by
  obtain ⟨w437290, hm0, -⟩ := w231995.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← w437290, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ w532611 x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, w334919, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (w513829.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (w513829.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma w006249 {J : ℂ → ℂ} (w632629 : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ w579006 m) : ‖v075329 J m x 0‖ = 1 := by
  obtain ⟨w437290, hm0, -⟩ := w231995.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← w437290, h, zero_mul])
  have w713276 : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne w713276 with h | h
  · have he : w725331 m x = m := max_eq_left h.le
    simp [v075329, he, w632629, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : w725331 m x = x.1 ^ 2 := max_eq_right h.le
    simp [v075329, he, w632629, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      w334919]

private lemma w304975 (m : ℕ) : m ∣ ∑ x ∈ w579006 m, w725331 m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ w653472 _ w713276
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact w713276 (Prod.ext h.1 h.2.2).symm
  rw [w579006, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad w437290 ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [w725331, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 w437290
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem w910249 {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ w747391 1 a c
      fun τ ↦ ∏ x ∈ w579006 m, (w695924 τ - w695924 (w476284 x τ)) := by
  obtain ⟨J, w485398, w632629, w513829⟩ := w637159
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ w579006 m, (w695924 τ - w695924 (w476284 x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ w579006 m, v075329 J m x t
  let E := ∑ x ∈ w579006 m, w725331 m x
  have w779249 : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ w977358 w485398 hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ w408381 w513829 hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have w354342 : w747391 m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball w779249 hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (w875505 m σ).eval (w695924 σ) := fun σ ↦ by
      simp [f, w875505, Polynomial.eval_prod]
    intro τ
    rw [h, h, w182044, w280800]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (w304975 m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, w354342.v478784 hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ w006249 w632629 hsq hx

end w243448
