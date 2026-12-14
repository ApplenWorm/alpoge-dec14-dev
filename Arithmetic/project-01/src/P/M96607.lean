import Mathlib
set_option autoImplicit false
set_option linter.deprecated false

namespace w675311.w776185.w308390
open MvPolynomial Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder
variable {n N : ℕ}
theorem w499379 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (Fin n → ℂ) → F} {y : Fin n → ℂ} (d : DifferentiableAt ℝ f y)
    (h : ∀ v, fderiv ℝ f y (I • v) = I • fderiv ℝ f y v) : DifferentiableAt ℂ f y := by
  refine (differentiableAt_iff_restrictScalars ℝ d).2 ⟨⟨⟨⟨fderiv ℝ f y, map_add _⟩, fun c v => ?_⟩, (fderiv ℝ f y).continuous⟩, rfl⟩
  show fderiv ℝ f y (c • v) = c • fderiv ℝ f y v
  rw [← re_add_im c, add_smul, add_smul, mul_smul, mul_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, Complex.coe_smul, map_add, map_smul, map_smul, h]
theorem w810144 {f g : (Fin n → ℂ) → Fin n → ℂ} {y : Fin n → ℂ} (d : DifferentiableAt ℝ f y) (d' : DifferentiableAt ℝ g y)
    (h : ∀ v, fderiv ℝ f y v + I • fderiv ℝ f y (I • v) = fderiv ℝ g y v + I • fderiv ℝ g y (I • v)) : DifferentiableAt ℂ (f - g) y := by
  refine w499379 (d.sub d') fun v => ?_
  have := h (I • v)
  rw [smul_smul, I_mul_I, neg_one_smul, map_neg, map_neg] at this
  rw [fderiv_sub d d', ContinuousLinearMap.sub_apply, ContinuousLinearMap.sub_apply]
  linear_combination (norm := module) this
theorem w959152 {f g : (Fin n → ℂ) → ℂ} {y : Fin n → ℂ} (d : DifferentiableAt ℝ f y) (d' : DifferentiableAt ℝ g y)
    (h : ∀ l, fderiv ℝ f y (Pi.single l 1) + I • fderiv ℝ f y (Pi.single l I) + (fderiv ℝ g y (Pi.single l 1) + I • fderiv ℝ g y (Pi.single l I)) = 0) :
    DifferentiableAt ℂ (f + g) y := by
  refine w499379 (d.add d') fun v => ?_
  rw [← Finset.univ_sum_single v, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e : ∀ z : ℂ, (Pi.single l z : Fin n → ℂ) = z.re • (Pi.single l 1 : Fin n → ℂ) + z.im • (Pi.single l I : Fin n → ℂ) := fun z => by
    rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add]
    simp
  have := h l
  rw [← Pi.single_smul, e (v l), e (I • v l), fderiv_add d d']
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, real_smul, smul_eq_mul, I_mul_re, I_mul_im, ofReal_neg] at this ⊢
  linear_combination (-(v l).im - I * (v l).re) * this + ((v l).re * (fderiv ℝ f y (Pi.single l I) + fderiv ℝ g y (Pi.single l I))) * I_mul_I
theorem hom {P : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : P.IsHomogeneous d) (a : ℂ) (x : Fin N → ℂ) : eval (a • x) P = a ^ d * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring
theorem w559493 {P : MvPolynomial (Fin N) ℂ} {d : ℕ} (h : P.IsHomogeneous d) (a : ℂ) (x v : Fin N → ℂ) :
    ∑ i, eval (a • x) (pderiv i P) * (a • v) i = a ^ d * ∑ i, eval x (pderiv i P) * v i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases d with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 h.totalDegree_le)]
    simp
  | succ d =>
    rw [hom (d := d) h.pderiv, Pi.smul_apply, smul_eq_mul]
    ring
theorem v113546 {M : Type} [TopologicalSpace M] (h c c' : OpenPartialHomeomorph M (Fin n → ℂ)) {m : M} (w005041 : m ∈ h.source) (w871141 : m ∈ c.source)
    (d1 : DifferentiableAt ℂ (c ∘ h.symm) (h m)) (d2 : DifferentiableAt ℂ (c' ∘ c.symm) (c m)) (u : Fin n → ℂ) :
    fderiv ℝ (c' ∘ c.symm) (c m) (fderiv ℝ (c ∘ h.symm) (h m) u) = fderiv ℝ (c' ∘ h.symm) (h m) u := by
  have e : (c ∘ h.symm) (h m) = c m := congrArg c (h.left_inv w005041)
  have : c' ∘ h.symm =ᶠ[𝓝 (h m)] (c' ∘ c.symm) ∘ (c ∘ h.symm) :=
    ((h.tendsto_symm w005041).eventually (c.open_source.mem_nhds w871141)).mono fun z k => congrArg c' (c.left_inv k).symm
  rw [this.fderiv_eq, fderiv_comp _ (e.symm ▸ d2.restrictScalars ℝ) (d1.restrictScalars ℝ), e]
  rfl
theorem v987712 {p : (Fin n → ℂ) → Fin N → ℂ} {H : (Fin n → ℂ) → Fin n → ℂ} {y : Fin n → ℂ} (hp : AnalyticAt ℂ p y) (hH : AnalyticAt ℂ H y) :
    AnalyticAt ℂ (fun z => fderiv ℂ p z (H z)) y := ((hp.fderiv.contDiffAt (n := ω)).clm_apply hH.contDiffAt).analyticAt
theorem nz {x : Fin N → ℂ} (h : x ≠ 0) : star x ⬝ᵥ x ≠ 0 := mt dotProduct_star_self_eq_zero.1 h
theorem w972899 {p Y : (Fin n → ℂ) → Fin N → ℂ} {y : Fin n → ℂ} (hp : AnalyticAt ℂ p y) (hY : AnalyticAt ℂ Y y) (h : p y ≠ 0) :
    DifferentiableAt ℝ (fun z => star (p z) ⬝ᵥ Y z / star (p z) ⬝ᵥ p z) y := by
  have k : ∀ {Y : (Fin n → ℂ) → Fin N → ℂ}, AnalyticAt ℂ Y y → DifferentiableAt ℝ (fun z => star (p z) ⬝ᵥ Y z) y := fun hY =>
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_pi.1 (hp.differentiableAt.restrictScalars ℝ) i).star.mul (differentiableAt_pi.1 (hY.differentiableAt.restrictScalars ℝ) i)
  exact (k hY).mul ((k hp).inv (nz h))
theorem v224196 {x : Fin N → ℂ} (h : x ≠ 0) (v u : Fin N → ℂ) (a b : ℂ) : star u ⬝ᵥ (b • v + a • x) / star x ⬝ᵥ x - star x ⬝ᵥ (b • v + a • x) * star u ⬝ᵥ x / (star x ⬝ᵥ x) ^ 2 =
    b * (star u ⬝ᵥ v / star x ⬝ᵥ x - star x ⬝ᵥ v * star u ⬝ᵥ x / (star x ⬝ᵥ x) ^ 2) := by
  have := nz h
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  field_simp
  ring
theorem w479638 (x y : Fin N → ℂ) (a : ℂ) : star (a • x) ⬝ᵥ (a • y) = star a * a * star x ⬝ᵥ y := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc]
theorem w869194 (x : Fin N → ℂ) {a : ℂ} (h : a ≠ 0) (i j : Fin N) : (a • x) i * star ((a • x) j) / star (a • x) ⬝ᵥ (a • x) = x i * star (x j) / star x ⬝ᵥ x := by
  rw [w479638, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, star_mul', ← mul_div_mul_left (x i * star (x j)) _ (mul_ne_zero (star_ne_zero.2 h) h)]
  ring
theorem ext {V : (Fin n → ℂ) → Fin N → ℂ} (l x : Fin N → ℂ) (L : (Fin N → ℂ) →L[ℂ] Fin n → ℂ) (h : star l ⬝ᵥ x = 1) (hV : AnalyticAt ℂ V (L x)) :
    (∀ i, AnalyticAt ℂ (fun z => ((star l ⬝ᵥ z) • V (L ((star l ⬝ᵥ z)⁻¹ • z))) i) x) ∧ Tendsto (fun z => (star l ⬝ᵥ z)⁻¹ • z) (𝓝 x) (𝓝 x) ∧ ∀ᶠ z in 𝓝 x, star l ⬝ᵥ z ≠ 0 := by
  have a : AnalyticAt ℂ (fun z : Fin N → ℂ => star l ⬝ᵥ z) x :=
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) i).analyticAt x)
  have b : AnalyticAt ℂ (fun z : Fin N → ℂ => (star l ⬝ᵥ z)⁻¹ • z) x := (a.inv (h.trans_ne one_ne_zero)).smul analyticAt_id
  have e : (star l ⬝ᵥ x)⁻¹ • x = x := by rw [h, inv_one, one_smul]
  exact ⟨analyticAt_pi_iff.1 (a.smul (hV.comp_of_eq ((L.analyticAt _).comp b) (congrArg L e))), by simpa only [ContinuousAt, e] using b.continuousAt,
    a.continuousAt.eventually_ne (h.trans_ne one_ne_zero)⟩
end w675311.w776185.w308390
