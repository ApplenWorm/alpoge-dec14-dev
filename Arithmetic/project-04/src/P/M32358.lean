import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194

variable {n : ℕ}

private lemma w715059 (ψ : v506607 n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (y₀ : v506607 n) (r : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ y ∈ ball y₀ r, ∀ z, ‖z - y‖ ≤ 1 →
      |ψ z - ψ y - fderiv ℝ ψ y (z - y)| ≤ K * ‖z - y‖ ^ 2 := by
  have w110546 : ContDiff ℝ ∞ (fderiv ℝ ψ) := hψ.fderiv_right (by simp)
  have w009678 : Continuous (fderiv ℝ (fderiv ℝ ψ)) := w110546.continuous_fderiv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_closedBall y₀ (r + 1)).exists_bound_of_continuousOn w009678.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun y hy z hz => ?_⟩
  have hsub : closedBall y ‖z - y‖ ⊆ closedBall y₀ (r + 1) := by
    intro x hx
    rw [mem_closedBall] at hx ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle x y y₀, (dist_eq_norm z y).symm ▸ hx]
  have w310462 : y ∈ closedBall y ‖z - y‖ := mem_closedBall_self (norm_nonneg _)
  have w552476 : z ∈ closedBall y ‖z - y‖ := by rw [mem_closedBall, dist_eq_norm]
  have w713509 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have w740659 : Differentiable ℝ (fderiv ℝ ψ) := w110546.differentiable (by simp)
  have hlip : ∀ x ∈ closedBall y ‖z - y‖, ‖fderiv ℝ ψ x - fderiv ℝ ψ y‖ ≤ max K 0 * ‖z - y‖ := by
    intro x hx
    have := (convex_closedBall y ‖z - y‖).norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ ψ)
      (fun x _ => w740659 x) (fun x hx => (hK x (hsub hx)).trans (le_max_left K 0)) w310462 hx
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _))
    rw [← dist_eq_norm]
    exact hx
  have hφ : ∀ x ∈ closedBall y ‖z - y‖, HasFDerivWithinAt (fun x => ψ x - fderiv ℝ ψ y x)
      (fderiv ℝ ψ x - fderiv ℝ ψ y) (closedBall y ‖z - y‖) x := fun x _ =>
    ((w713509 x).hasFDerivAt.sub (fderiv ℝ ψ y).hasFDerivAt).hasFDerivWithinAt
  have := (convex_closedBall y ‖z - y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le hφ hlip w310462 w552476
  rw [Real.norm_eq_abs] at this
  calc |ψ z - ψ y - fderiv ℝ ψ y (z - y)| = |ψ z - fderiv ℝ ψ y z - (ψ y - fderiv ℝ ψ y y)| := by
        rw [map_sub]; ring_nf
    _ ≤ max K 0 * ‖z - y‖ * ‖z - y‖ := this
    _ = max K 0 * ‖z - y‖ ^ 2 := by ring

private lemma w537408 (L : v506607 n →L[ℝ] ℝ) :
    ∃ a : Fin n → ℂ, ∀ v : v506607 n, (∑ j, a j * v j).re = L v := by
  refine ⟨fun j => (L (w984732 j) : ℂ) - I * (L (I • w984732 j) : ℂ), fun v => ?_⟩
  have w573381 : v = ∑ j, ((v j).re • w984732 j + (v j).im • (I • w984732 j)) := by
    conv_lhs => rw [← Finset.univ_sum_single v]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext i
    by_cases hij : i = j
    · subst hij
      simp [w984732]
    · simp [w984732, hij]
  conv_rhs => rw [w573381]
  simp only [map_sum, map_add, map_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re]
  ring

private lemma w346066 (L : v506607 n →L[ℝ] ℝ) (c s : ℝ) (y : v506607 n) :
    ∃ h : v506607 n → ℂ, ContDiff ℂ ∞ h ∧ ∀ z, ‖h z‖ ^ 2 = Real.exp (s * (c + L (z - y))) := by
  obtain ⟨a, ha⟩ := w537408 L
  refine ⟨fun z => Complex.exp (((s / 2 : ℝ) : ℂ) * ((c : ℂ) + ∑ j, a j * (z j - y j))), ?_, fun z => ?_⟩
  · fun_prop
  · rw [Complex.norm_exp, ← Real.exp_nat_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re]
    have := ha (z - y)
    simp only [Pi.sub_apply] at this
    rw [this]
    congr 1
    push_cast
    ring

private lemma w749071 (g h : v506607 n → ℂ) (z v : v506607 n)
    (hg : DifferentiableAt ℝ g z) (hh : DifferentiableAt ℂ h z) :
    w117638 (fun x => g x * h x) z v = h z * w117638 g z v := by
  have hh' := hh.hasFDerivAt.restrictScalars ℝ
  have hgh : HasFDerivAt (fun x => g x * h x)
      (g z • (fderiv ℂ h z).restrictScalars ℝ + h z • fderiv ℝ g z) z := hg.hasFDerivAt.mul hh'
  unfold w117638
  rw [hgh.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  linear_combination (g z * fderiv ℂ h z v / 2) * I_mul_I

private lemma w643760 (g : v506607 n → ℂ) (z v : v506607 n) (hz : z ∉ tsupport g) :
    w117638 g z v = 0 := by
  have h0 : fderiv ℝ g z = 0 := by
    rw [(notMem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
    exact fderiv_const_apply _
  simp [w117638, h0]

theorem w972083 : w716172 := by
  intro n y₀ r w ψ hψ hpk C
  obtain ⟨K, hK0, hK⟩ := w715059 ψ hψ y₀ r
  obtain ⟨τ, hτ, w000881⟩ := hpk (C * Real.toNNReal (Real.exp (2 * K)))
  refine ⟨τ, hτ, ?_⟩
  filter_upwards [w000881, eventually_ge_atTop ⌈τ⁻¹⌉₊] with m hm hm1
  obtain ⟨k, g, hk, hg, hdisj, w749115⟩ := hm
  choose hgt y hyU hyr using hg
  choose h w270960 w427098 using fun i => w346066 (fderiv ℝ ψ (y i)) (ψ (y i)) (m * τ) (y i)
  have w551961 : 0 < τ := hτ.1
  have w770460 : 1 ≤ τ * m := by
    have h1 : τ⁻¹ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm1)
    have := mul_le_mul_of_nonneg_left h1 w551961.le
    rwa [mul_inv_cancel₀ w551961.ne'] at this
  have w696798 : ∀ z, Real.exp (-((m : ℝ) • (w + τ • ψ)) z) =
      Real.exp (-((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) z) * Real.exp (-(m * τ * ψ z)) := by
    intro z
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero]
    rw [← Real.exp_add]
    ring_nf
  have hfac : ∀ i, ∀ z ∈ tsupport (g i), Real.exp (-K) ≤ ‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z)) ∧
      ‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z)) ≤ Real.exp K := by
    intro i z hz
    have hd := hyr i z hz
    have w143865 : 0 ≤ ‖z - y i‖ ^ 2 := sq_nonneg _
    have w399561 : ‖z - y i‖ ≤ 1 := by
      by_contra hc
      replace hc := not_le.mp hc
      have : 1 < ‖z - y i‖ ^ 2 := by nlinarith
      nlinarith
    have hR := hK (y i) (hyU i) z w399561
    rw [w427098, ← Real.exp_add]
    have w146161 : 0 ≤ (m : ℝ) * τ := by positivity
    have hb : |(m : ℝ) * τ * (ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i))| ≤ K := by
      rw [abs_mul, abs_of_nonneg w146161]
      calc (m : ℝ) * τ * |ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i)|
          ≤ (m : ℝ) * τ * (K * ‖z - y i‖ ^ 2) := mul_le_mul_of_nonneg_left hR w146161
        _ = K * (τ * m * ‖z - y i‖ ^ 2) := by ring
        _ ≤ K * 1 := mul_le_mul_of_nonneg_left hd hK0
        _ = K := mul_one K
    have he : (m : ℝ) * τ * (ψ (y i) + fderiv ℝ ψ (y i) (z - y i)) + -(m * τ * ψ z) =
        -((m : ℝ) * τ * (ψ z - ψ (y i) - fderiv ℝ ψ (y i) (z - y i))) := by ring
    rw [he]
    constructor
    · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).2])
    · exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1])
  refine ⟨k, fun i z => g i z * h i z, ?_, fun i => ⟨⟨(hgt i).1.mul ((w270960 i).restrict_scalars ℝ),
    (hgt i).2.1.mul_right, (tsupport_mul_subset_left).trans (hgt i).2.2⟩, y i, hyU i,
    fun z hz => hyr i z (tsupport_mul_subset_left hz)⟩,
    fun i j hij => (hdisj hij).mono tsupport_mul_subset_left tsupport_mul_subset_left, fun i => ?_⟩
  · have h1 : (1 : ℝ) ≤ Real.exp (2 * K) := Real.one_le_exp (by linarith)
    calc (C : ℝ) * τ * m ^ n ≤ ((C : ℝ) * Real.exp (2 * K)) * τ * m ^ n := by
          gcongr
          exact le_mul_of_one_le_right C.2 h1
      _ = ((C * Real.toNNReal (Real.exp (2 * K)) : NNReal) : ℝ) * τ * m ^ n := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le]
      _ ≤ k := hk
  have hA : v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 (fun x => g i x * h i x) z (w984732 j))
        ((m : ℝ) • (w + τ • ψ)) ≤ ENNReal.ofReal (Real.exp K) *
        v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 (g i) z (w984732 j)) ((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) := by
    unfold v296260
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hdb : ∀ j, w117638 (fun x => g i x * h i x) z (w984732 j) = h i z * w117638 (g i) z (w984732 j) := fun j =>
      w749071 _ _ _ _ (((hgt i).1.differentiable (by simp)) z)
        (((w270960 i).differentiable (by simp)) z)
    have hns : (w142498 fun j => w117638 (fun x => g i x * h i x) z (w984732 j)) =
        ‖h i z‖ ^ 2 * w142498 fun j => w117638 (g i) z (w984732 j) := by
      simp only [w142498, hdb, norm_mul, mul_pow, Finset.mul_sum]
    beta_reduce
    rw [hns, w696798]
    have h0 : 0 ≤ (w142498 fun j => w117638 (g i) z (w984732 j)) := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hz : z ∈ tsupport (g i)
    · have := mul_le_mul_of_nonneg_left (hfac i z hz).2
        (mul_nonneg h0 (Real.exp_pos (-((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) z)).le)
      calc _ = (w142498 fun j => w117638 (g i) z (w984732 j)) * Real.exp (-((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) z) *
            (‖h i z‖ ^ 2 * Real.exp (-(m * τ * ψ z))) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · have : (w142498 fun j => w117638 (g i) z (w984732 j)) = 0 := by
        simp [w142498, w643760 _ _ _ hz]
      simp [this]
  have hB : ENNReal.ofReal (Real.exp (-K)) *
        v296260 (ball y₀ r) (fun z => ‖g i z‖ ^ 2) ((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) ≤
      v296260 (ball y₀ r) (fun z => ‖g i z * h i z‖ ^ 2) ((m : ℝ) • (w + τ • ψ)) := by
    unfold v296260
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    beta_reduce
    rw [w696798, norm_mul, mul_pow]
    by_cases hz : z ∈ tsupport (g i)
    · have := mul_le_mul_of_nonneg_left (hfac i z hz).1
        (mul_nonneg (sq_nonneg ‖g i z‖) (Real.exp_pos (-((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) z)).le)
      calc _ = ‖g i z‖ ^ 2 * Real.exp (-((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) z) * Real.exp (-K) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have e : ENNReal.ofReal (Real.exp (2 * K)) * ENNReal.ofReal (Real.exp (-K)) = ENNReal.ofReal (Real.exp K) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have w713276 : ENNReal.ofReal (Real.exp (-K)) ≠ 0 := by simp [Real.exp_pos]
  calc (C : ENNReal) * v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 (fun x => g i x * h i x) z (w984732 j))
        ((m : ℝ) • (w + τ • ψ))
      ≤ C * (ENNReal.ofReal (Real.exp K) *
        v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 (g i) z (w984732 j)) ((m : ℝ) • (w + τ • (0 : v506607 n → ℝ)))) := by
        gcongr
    _ = ((C * Real.toNNReal (Real.exp (2 * K)) : NNReal) : ENNReal) *
        v296260 (ball y₀ r) (fun z => w142498 fun j => w117638 (g i) z (w984732 j)) ((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) *
        ENNReal.ofReal (Real.exp (-K)) := by
        rw [ENNReal.coe_mul, ← e]
        change _ = (C : ENNReal) * ENNReal.ofReal (Real.exp (2 * K)) * _ * _
        ring
    _ < ENNReal.ofReal (τ * m) * v296260 (ball y₀ r) (fun z => ‖g i z‖ ^ 2) ((m : ℝ) • (w + τ • (0 : v506607 n → ℝ))) *
        ENNReal.ofReal (Real.exp (-K)) := by
        rw [mul_comm _ (ENNReal.ofReal (Real.exp (-K))), mul_comm _ (ENNReal.ofReal (Real.exp (-K)))]
        exact ENNReal.mul_lt_mul_right w713276 ENNReal.ofReal_ne_top (w749115 i)
    _ ≤ ENNReal.ofReal (τ * m) * v296260 (ball y₀ r) (fun z => ‖g i z * h i z‖ ^ 2) ((m : ℝ) • (w + τ • ψ)) := by
        rw [mul_assoc, mul_comm (v296260 _ _ _)]
        gcongr

end w439130.w772194
