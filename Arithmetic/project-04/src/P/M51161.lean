import P.M61363

noncomputable section

open Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace w439130.w772194.w083590

theorem w660456 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (fun y => (Matrix.of (c y)).det) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  simp only [Matrix.det_apply, Matrix.of_apply, Units.smul_def]
  exact ContDiffOn.sum fun σ _ => (contDiffOn_prod fun i _ => he (σ i) i).const_smul _

theorem v639370 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {c : E → Fin k → Fin k → ℂ} {U : Set E} (hc : ContDiffOn ℝ ∞ c U)
    (w557112 : ∀ y ∈ U, (Matrix.of (c y)).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y i j => (Matrix.of (c y))⁻¹ i j : E → Fin k → Fin k → ℂ) U := by
  have he : ∀ i j, ContDiffOn ℝ ∞ (fun y => c y i j) U := fun i j =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hc i) j
  refine contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((w660456 hc).inv w557112).mul ?_
  have hu : ContDiffOn ℝ ∞ (fun y a b => (Matrix.of (c y)).updateRow j (Pi.single i 1) a b :
      E → Fin k → Fin k → ℂ) U := by
    refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
    by_cases hab : a = j
    · subst hab
      simp only [Matrix.updateRow_self]
      exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hab, Matrix.of_apply]
      exact he a b
  exact w660456 hu

theorem w127883 {E : Type} [TopologicalSpace E] {k : ℕ} {c : E → Fin k → Fin k → ℂ} {y₀ : E}
    (hc : ContinuousAt c y₀) (w735293 : ∀ y, (Matrix.of (c y)).IsHermitian) (h : (Matrix.of (c y₀)).PosDef) :
    ∀ᶠ y in 𝓝 y₀, (Matrix.of (c y)).PosDef := by
  have hF : Continuous fun p : (Fin k → Fin k → ℂ) × v506607 k =>
      (star p.2 ⬝ᵥ (Matrix.of p.1) *ᵥ p.2).re := by
    simp only [dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
    fun_prop
  have hK : IsCompact (sphere (0 : v506607 k) 1) := isCompact_sphere 0 1
  have w000881 : ∀ᶠ y in 𝓝 y₀, ∀ v ∈ sphere (0 : v506607 k) 1,
      0 < (star v ⬝ᵥ (Matrix.of (c y)) *ᵥ v).re := by
    refine hK.eventually_forall_of_forall_eventually fun v w573381 => ?_
    have w961853 : v ≠ 0 := by
      intro w961853
      simp [w961853] at w573381
    have hpos : 0 < (star v ⬝ᵥ (Matrix.of (c y₀)) *ᵥ v).re :=
      (Complex.pos_iff.1 (h.dotProduct_mulVec_pos w961853)).1
    have hcont : ContinuousAt (fun p : E × v506607 k => (star p.2 ⬝ᵥ (Matrix.of (c p.1)) *ᵥ p.2).re)
        (y₀, v) :=
      hF.continuousAt.comp (f := fun p : E × v506607 k => (c p.1, p.2))
        ((hc.comp continuousAt_fst).prodMk continuousAt_snd)
    exact hcont.eventually (lt_mem_nhds hpos)
  filter_upwards [w000881] with y hy
  refine PosDef.of_dotProduct_mulVec_pos (w735293 y) fun x hx => ?_
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  set u : v506607 k := ((‖x‖ : ℂ)⁻¹) • x with w428303
  have hu : u ∈ sphere (0 : v506607 k) 1 := by
    rw [mem_sphere_zero_iff_norm, w428303, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hnx, inv_mul_cancel₀ hnx.ne']
  have hxu : x = (‖x‖ : ℂ) • u := by
    rw [w428303, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hnx.ne'), one_smul]
  have w795422 := hy u hu
  have w588651 : (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u).im = 0 :=
    (w735293 y).im_star_dotProduct_mulVec_self u
  have heq : star x ⬝ᵥ (Matrix.of (c y)) *ᵥ x =
      ((‖x‖ ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (Matrix.of (c y)) *ᵥ u) := by
    conv_lhs => rw [hxu]
    rw [star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct]
    simp only [smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [heq, Complex.pos_iff]
  constructor
  · rw [Complex.re_ofReal_mul]
    positivity
  · rw [Complex.im_ofReal_mul, w588651, mul_zero]

theorem w916361 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {G : E → Fin k → Fin k → ℂ} {η : E → v506607 k} {z : E} {n : WithTop ℕ∞} (hG : ContDiffAt ℝ n G z)
    (hη : ContDiffAt ℝ n η z) : ContDiffAt ℝ n (fun t => w098123 (Matrix.of (G t)) (η t)) z := by
  have w415612 : ∀ i j, ContDiffAt ℝ n (fun t => G t i j) z := fun i j =>
    contDiffAt_pi.1 (contDiffAt_pi.1 hG i) j
  have w341945 : ∀ i, ContDiffAt ℝ n (fun t => η t i) z := fun i => contDiffAt_pi.1 hη i
  have hs : ∀ i, ContDiffAt ℝ n (fun t => star (η t i)) z := fun i =>
    Complex.conjCLE.contDiff.contDiffAt.comp z (w341945 i)
  simp only [w098123, dotProduct, mulVec, Matrix.of_apply, Pi.star_apply]
  refine Complex.reCLM.contDiff.contDiffAt.comp z ?_
  exact ContDiffAt.sum fun i _ => (hs i).mul (ContDiffAt.sum fun j _ => (w415612 i j).mul (w341945 j))

theorem w069511 {k : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (w142498 : v506607 k → ℝ) := by
  show ContDiff ℝ n (fun v : v506607 k => ∑ i, ‖v i‖ ^ 2)
  exact ContDiff.sum fun i _ => (contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ i)

end w439130.w772194.w083590
