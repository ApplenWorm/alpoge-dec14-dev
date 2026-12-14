import P.M47487

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex
open scoped ContDiff ComplexOrder

namespace w675311.w776185.v804937

theorem v455516 {P V : Type} [TopologicalSpace P] [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V] {K : Set P}
    (hK : IsCompact K) (f : P → V → ℝ) (h : V → ℝ) (hf : Continuous fun p : P × V => f p.1 p.2) (hh : Continuous h)
    (f2 : ∀ p (r : ℝ) v, f p (r • v) = r ^ 2 * f p v) (h2 : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v)
    (pos : ∀ v ≠ 0, 0 < h v) : ∃ C, ∀ p ∈ K, ∀ v, f p v ≤ C * h v := by
  have ne : ∀ v ∈ sphere (0 : V) 1, v ≠ 0 := fun v w573381 => ne_of_mem_sphere w573381 one_ne_zero
  obtain ⟨C, hC⟩ := (hK.prod (isCompact_sphere (0 : V) 1)).bddAbove_image (f := fun p : P × V => f p.1 p.2 / h p.2)
    (hf.continuousOn.div (hh.comp continuous_snd).continuousOn fun p hp => (pos _ (ne _ hp.2)).ne')
  refine ⟨C, fun p hp v => ?_⟩
  by_cases w573381 : v = 0
  · have e1 := f2 p 0 v
    have e2 := h2 0 v
    rw [zero_smul] at e1 e2
    rw [w573381, e1, e2]
    simp
  · have n0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 w573381
    have m : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    have e : f p (‖v‖⁻¹ • v) / h (‖v‖⁻¹ • v) ≤ C := hC ⟨(p, ‖v‖⁻¹ • v), ⟨hp, m⟩, rfl⟩
    rwa [f2, h2, mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero n0)), div_le_iff₀ (pos v w573381)] at e

variable {n : ℕ}

theorem w756099 (w : E n) : w671236 1 w = ∑ j, ‖w j‖ ^ 2 := by
  simp only [w671236, Matrix.one_mulVec, dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem w030235 {A : E n →L[ℝ] E n} (h : ∀ w, w671236 1 (A w) ≤ w671236 1 w) : ‖A‖ ≤ n + 1 := by
  refine A.opNorm_le_bound (by positivity) fun w => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  have h1 := h w
  rw [w756099, w756099] at h1
  have h2 : ‖A w j‖ ^ 2 ≤ ∑ j, ‖A w j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖A w j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖w j‖ ^ 2 ≤ n * ‖w‖ ^ 2 :=
    (Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm w j) 2).trans (by simp)
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg ‖w‖), mul_nonneg n0 (sq_nonneg ‖w‖), sq_nonneg ‖w‖]

section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E n → F} {y : E n}

theorem v275329 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] (h : w237326) (hf : w608761 f y) :
    ContDiffAt ℝ ∞ f y := by
  obtain ⟨O, hO, op, m⟩ := _root_.eventually_nhds_iff.1 hf
  exact ((h (E n) F f O op fun z hz => (hO z hz).differentiableWithinAt).contDiffAt (op.mem_nhds m)).restrict_scalars ℝ

theorem v957874 [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (hf : DifferentiableAt ℂ f y) (v : E n) :
    fderiv ℝ f y (I • v) = I • fderiv ℝ f y v := by
  rw [hf.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ f y).map_smul I v

theorem w193539 (hf : DifferentiableAt ℂ f y) (k : Fin n) : v024928 k f y = 0 := by
  have e : (Pi.single k I : E n) = I • (Pi.single k 1 : E n) := by rw [← Pi.single_smul', smul_eq_mul, mul_one]
  rw [v024928, e, v957874 hf, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero]

theorem w310048 (T : F →L[ℂ] F) (hf : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun z => T (f z)) y :=
  (T.restrictScalars ℝ).contDiff.contDiffAt.comp y hf

end

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : w451715 n V)

theorem w392706 {f f' : E n → V} {y : E n} (h : f =ᶠ[𝓝 y] f') : G.w544493 f y = G.w544493 f' y := by
  simp only [w451715.w544493, w451715.w323049, w451715.w317159, w044465, v024928, h.fderiv_eq]

theorem w602848 : ∃ Φ : (E n →L[ℝ] V) →+ V, ∀ f y, G.w317159 f y = Φ (fderiv ℝ f y) := by
  refine ⟨AddMonoidHom.mk' (fun D => ∑ j, G.b j ((1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))))
    fun D D' => ?_, fun _ _ => rfl⟩
  simp only [ContinuousLinearMap.add_apply, smul_add, map_add, Finset.sum_add_distrib]
  abel

theorem w404022 (a b c : E n) : G.w136914 (a - b + c) = G.w136914 a - G.w136914 b + G.w136914 c := by
  simp only [w451715.w136914, smul_add, smul_sub, map_add, map_sub]
  abel

theorem w707377 : G.w076561 0 = 0 := by simp [w451715.w076561, v034485]

variable [FiniteDimensional ℂ V]

theorem w086941 (h2 : w306521) (h4 : w544336) {B : E n →L[ℝ] E n} (hB : w368574 B) (pos : 0 < B.det) (v : V) :
    G.q (G.Γ B v) (G.σ (pull B 1) (G.Γ B v)) / (pull B 1).det = G.q v (G.σ 1 v) := by
  obtain ⟨-, -, -, -, w120277, -⟩ := h2 n V G
  obtain ⟨-, -, -, -, -, -, -, l⟩ := h4 n V G 1 Matrix.PosDef.one
  obtain ⟨-, d, -, -, s⟩ := l B hB pos.ne'
  have hs : G.σ (pull B 1) (G.Γ B v) = G.Γ B (G.σ 1 v) := (congrArg (fun T : V →L[ℂ] V => T v) s).symm
  rw [d, Matrix.det_one, mul_one, hs, w120277, mul_div_cancel_left₀ _ (ofReal_ne_zero.2 pos.ne')]

theorem bound (h0 : w175199) (h2 : w306521) (h4 : w544336) (h5 : w779446) : ∃ C, ∀ (g g' : w427199 n)
    (A : E n →L[ℝ] E n) (u : V), g.PosDef → g'.PosDef → w368574 A → (∀ w, w671236 g' (A w) ≤ w671236 g w) →
      (G.q (G.Γ A u) (G.σ g (G.Γ A u)) / g.det).re ≤ C * (G.q u (G.σ g' u) / g'.det).re := by
  obtain ⟨g1, g2, w731638, -⟩ := h2 n V G
  obtain ⟨w456038, w475049, -⟩ := h0 n
  haveI : ProperSpace V := FiniteDimensional.proper ℂ V
  haveI : ProperSpace (E n →L[ℝ] E n) := FiniteDimensional.proper ℝ _
  obtain ⟨h, hh⟩ : ∃ h : V → ℝ, ∀ v, h v = (G.q v (G.σ 1 v)).re := ⟨_, fun _ => rfl⟩
  have hc : Continuous h := by
    rw [funext hh]
    exact continuous_re.comp (G.q.continuous.clm_apply (G.σ 1).continuous)
  have hom : ∀ (r : ℝ) v, h (r • v) = r ^ 2 * h v := fun r v => by
    have hs : r • v = (r : ℂ) • v := rfl
    rw [hh, hh, hs, map_smulₛₗ G.q, conj_ofReal, map_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
      smul_eq_mul, re_ofReal_mul, re_ofReal_mul]
    ring
  obtain ⟨C, hC⟩ := v455516 (isCompact_closedBall (0 : E n →L[ℝ] E n) (n + 1)) (fun A v => h (G.Γ A v)) h
    (hc.comp ((w731638.continuous.comp continuous_fst).clm_apply continuous_snd)) hc
    (fun A r v => by rw [← hom]; exact congrArg h ((G.Γ A).map_smul (r : ℂ) v)) hom
    fun v w573381 => by rw [hh]; exact (h5 n V G 1 Matrix.PosDef.one).2.2.1 v w573381
  refine ⟨C, fun g g' A u hg hg' _ le => ?_⟩
  obtain ⟨-, -, B, w962288, w635617, -, e1, e2, pB, rfl⟩ := w475049 g hg
  obtain ⟨-, -, B', w715866, w944393, -, -, w376330, w987587, rfl⟩ := w475049 g' hg'
  have ap : ∀ (X Y : E n →L[ℝ] E n) (v : V), G.Γ Y (G.Γ X v) = G.Γ (X ∘L Y) v := fun X Y v =>
    (congrArg (fun T : V →L[ℂ] V => T v) (g2 X Y)).symm
  obtain ⟨v, rfl⟩ : ∃ v, u = G.Γ B' v := ⟨G.Γ w715866 u, by rw [ap, w376330, g1]; rfl⟩
  have e : G.Γ A (G.Γ B' v) = G.Γ B (G.Γ ((B' ∘L A) ∘L w962288) v) := by
    rw [ap, ap, ContinuousLinearMap.comp_assoc _ w962288, e2, ContinuousLinearMap.comp_id]
  rw [e, w086941 G h2 h4 w635617 pB, w086941 G h2 h4 w944393 w987587, ← hh, ← hh]
  refine hC _ (mem_closedBall_zero_iff.2 (w030235 fun w => ?_)) v
  have l := le (w962288 w)
  rw [((w456038 B w635617).2.2.2.2.2 1).2.1, ((w456038 B' w944393).2.2.2.2.2 1).2.1,
    show B (w962288 w) = w from congrArg (fun T : E n →L[ℝ] E n => T w) e1] at l
  exact l

theorem w010643 (h3 : w451153) {A : E n →L[ℝ] E n} (hA : w368574 A) (v : V) : G.Γ A (G.N v) = G.N (G.Γ A v) := by
  obtain ⟨-, -, -, w485701, w531433, -⟩ := h3 n V G
  have e := (w485701 A (w473444 n) (w473444 n) (ContinuousLinearMap.ext fun y => (hA y).symm)).1
  rw [w531433, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, map_smul]
  exact congrArg (fun T : V →L[ℂ] V => -I • T v) e

theorem w074285 (h : w143577) {f : E n → V} {y : E n} (hf : ContDiffAt ℝ ∞ f y) :
    (2 : ℂ) • G.w317159 f y = G.w544493 f y - G.N (G.w544493 f y) + G.w544493 (fun z => G.N (f z)) y := by
  obtain ⟨-, -, -, -, e, -⟩ := h n V G f y hf
  have e' : G.w544493 f y = G.w323049 f y + G.w317159 f y := rfl
  linear_combination (norm := module) e - e'

theorem w768926 (h3 : w451153) {W : E n → E n} {f : E n → V} {y : E n} (hW : ContDiffAt ℝ ∞ W y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.w136914 (W z) (f z)) y := by
  have w778716 : ∀ w, G.w136914 w = ∑ j, w j • G.a' j := fun w => ((h3 n V G).1 0 w).2.2.2
  simp only [w778716, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.1 hW j).smul (w310048 (G.a' j) hf)

theorem split (h2 : w306521) (h3 : w451153) (c : ℂ) {A : E n →L[ℝ] E n} (hA : w368574 A) (w W W' : E n) (v : V) :
    c • G.Γ A (G.w136914 w v) =
      ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) + G.w136914 W (c • G.Γ A v) - c • G.Γ A (G.w136914 W' v) := by
  have e1 : ∑ j, (c * (w - A W + W') j) • G.Γ A (G.a' j v) = c • G.Γ A (G.w136914 (w - A W + W') v) := by
    rw [((h3 n V G).1 0 (w - A W + W')).2.2.2, ContinuousLinearMap.sum_apply, map_sum, Finset.smul_sum]
    simp only [ContinuousLinearMap.smul_apply, map_smul, mul_smul]
  have e2 : G.Γ A (G.w136914 (A W) v) = G.w136914 W (G.Γ A v) :=
    congrArg (fun T : V →L[ℂ] V => T v) (((h2 n V G).2.2.2.2.2 A hA).2.2.1 W)
  rw [e1, w404022, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub, e2, map_smul]
  module

variable (hO : w237326) (h3 : w451153) (hD : w143577) (hN : w586196) {τ : E n → E n} {y : E n} (hτ : w608761 τ y)
include hO h3 hD hN hτ

theorem w745429 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) :
    G.w317159 (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.w317159 f (τ y)) := by
  have sτ := v275329 hO hτ
  have n1 := hN n V G f τ y sτ hf
  have w570428 := hN n V G _ τ y sτ (w310048 G.N hf)
  have ev : (fun z => G.N (G.Γ (fderiv ℝ τ z) (f (τ z)))) =ᶠ[𝓝 y] fun z => G.Γ (fderiv ℝ τ z) (G.N (f (τ z))) :=
    hτ.mono fun z hz => (w010643 G h3 (v957874 hz) _).symm
  refine smul_right_injective V (two_ne_zero (α := ℂ)) ?_
  change (2 : ℂ) • _ = (2 : ℂ) • _
  rw [← map_smul, w074285 G hD n1.1, w074285 G hD hf, w392706 G ev, n1.2, w570428.2, map_add, map_sub,
    w010643 G h3 (v957874 hτ.self_of_nhds)]

theorem v233583 {f : E n → V} (hf : ContDiffAt ℝ ∞ f (τ y)) {ψ : E n → ℂ} (hψ : w608761 ψ y) :
    ContDiffAt ℝ ∞ (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
      G.w317159 (fun z => ψ z • G.Γ (fderiv ℝ τ z) (f (τ z))) y = ψ y • G.Γ (fderiv ℝ τ y) (G.w317159 f (τ y)) := by
  have n1 := (hN n V G f τ y (v275329 hO hτ) hf).1
  have w151122 := v275329 hO hψ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, e, -⟩ := hD n V G _ y n1
  refine ⟨w151122.smul n1, ?_⟩
  rw [e ψ w151122, w745429 G hO h3 hD hN hτ hf]
  simp only [w193539 hψ.self_of_nhds, zero_smul, Finset.sum_const_zero, add_zero]

theorem w746894 (h2 : w306521) {W w W' : E n → E n} {φ : E n → ℂ} {u : E n → V} (hφ : w608761 φ y)
    (hu : ContDiffAt ℝ ∞ u (τ y)) (h0 : G.w317159 u (τ y) = 0) :
    G.w317159 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 ∧
      (ContDiffAt ℝ ∞ W y → ContDiffAt ℝ ∞ W' (τ y) → w608761 (fun z => w z - fderiv ℝ τ z (W z) + W' (τ z)) y →
        ContDiffAt ℝ ∞ (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (w z) (u (τ z)))) y ∧
        G.w317159 (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (w z) (u (τ z)))) y =
          G.w076561 (fderiv ℝ W y) (φ y • G.Γ (fderiv ℝ τ y) (u (τ y))) -
            φ y • G.Γ (fderiv ℝ τ y) (G.w076561 (fderiv ℝ W' (τ y)) (u (τ y)))) := by
  have w450000 := v233583 G hO h3 hD hN hτ hu hφ
  have z0 : G.w317159 (fun z => φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) y = 0 := by rw [w450000.2, h0, map_zero, smul_zero]
  refine ⟨z0, fun hW hW' hH => ?_⟩
  have hj : ∀ j, w608761 (fun z => φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) y := fun j =>
    (Eventually.and hφ hH).mono fun z hz => hz.1.mul (differentiableAt_pi.1 hz.2 j)
  have bu : ∀ X : E n → E n, ContDiffAt ℝ ∞ X (τ y) →
      G.w317159 (fun z => G.w136914 (X z) (u z)) (τ y) = G.w076561 (fderiv ℝ X (τ y)) (u (τ y)) := fun X hX => by
    have e := ((hD n V G u (τ y) hu).2.2.2.2.2.2.2.2.2.2.2 X hX).1
    rwa [h0, map_zero, add_zero] at e
  have w934057 : ∀ j, G.w317159 (fun x => G.a' j (u x)) (τ y) = 0 := fun j => by
    have e := bu (fun _ => Pi.single j 1) contDiffAt_const
    rw [(hasFDerivAt_const _ _).fderiv, w707377] at e
    exact e
  have T1 := fun j => v233583 G hO h3 hD hN hτ (w310048 (G.a' j) hu) (hj j)
  have w799211 := w768926 G h3 hW w450000.1
  have w074002 := ((hD n V G _ y w450000.1).2.2.2.2.2.2.2.2.2.2.2 W hW).1
  rw [z0, map_zero, add_zero] at w074002
  have w561525 := v233583 G hO h3 hD hN hτ (w768926 G h3 hW' hu) hφ
  rw [bu W' hW'] at w561525
  have ev : (fun z => φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (w z) (u (τ z)))) =ᶠ[𝓝 y] fun z =>
      ∑ j, (φ z * (w z - fderiv ℝ τ z (W z) + W' (τ z)) j) • G.Γ (fderiv ℝ τ z) (G.a' j (u (τ z))) +
        G.w136914 (W z) (φ z • G.Γ (fderiv ℝ τ z) (u (τ z))) - φ z • G.Γ (fderiv ℝ τ z) (G.w136914 (W' (τ z)) (u (τ z))) :=
    hτ.mono fun z hz => split G h2 h3 _ (v957874 hz) _ _ _ _
  refine ⟨(((ContDiffAt.sum fun j _ => (T1 j).1).add w799211).sub w561525.1).congr_of_eventuallyEq ev, ?_⟩
  obtain ⟨Φ, hΦ⟩ := w602848 G
  have D := (((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => ((T1 j).1.differentiableAt (by simp)).hasFDerivAt).fun_add
    (w799211.differentiableAt (by simp)).hasFDerivAt).fun_sub (w561525.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [hΦ, ev.fderiv_eq, D, map_sub, map_add, map_sum, ← hΦ, ← hΦ, w074002, w561525.2,
    Finset.sum_eq_zero fun j _ => by rw [← hΦ, (T1 j).2, w934057, map_zero, smul_zero], zero_add]

end w675311.w776185.v804937
