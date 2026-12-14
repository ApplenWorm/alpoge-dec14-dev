import P.M21129

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace w675311.w776185.w214124
variable {n N : ℕ}
theorem w394187 (x u v : E N) : w530770 x (u + v) = w530770 x u + w530770 x v := dotProduct_add _ _ _
theorem w335579 (x : E N) (a : ℂ) (u : E N) : w530770 x (a • u) = a * w530770 x u := dotProduct_smul _ _ _
theorem w114855 (x y : E N) : star (w530770 x y) = w530770 y x := by simp [w530770, dotProduct, mul_comm]
theorem w043670 (x u v : E N) : w530770 (u + v) x = w530770 u x + w530770 v x := by rw [← w114855, w394187, star_add, w114855, w114855]
theorem w379877 (x : E N) (a : ℂ) (u : E N) : w530770 (a • u) x = star a * w530770 u x := by rw [← w114855, w335579, star_mul', w114855]
theorem w210725 {x : E N} (h : x ≠ 0) : 0 < w530770 x x := dotProduct_star_self_pos_iff.2 h
def w387038 (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := w530770 u' u / w530770 x₀ x - w530770 x₀ u * w530770 u' x / w530770 x₀ x ^ 2
  map_add' u v := by rw [w394187, w394187]; ring
  map_smul' a u := by rw [w335579, w335579, RingHom.id_apply, smul_eq_mul]; ring
theorem w200151 {x₀ x : E N} (h : w530770 x₀ x ≠ 0) (u' : E N) : w387038 x₀ x u' x = 0 := by
  show w530770 u' x / w530770 x₀ x - w530770 x₀ x * w530770 u' x / w530770 x₀ x ^ 2 = 0
  field_simp
  ring
theorem w359431 (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : w387038 x₀ x u' (D w) = ∑ j, w j * w387038 x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem w263707 {x₀ x : E N} (h : w530770 x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    w387038 x₀ x u' (a • x + D w) = ∑ j, w j * w387038 x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, w200151 h, smul_zero, zero_add, w359431]
theorem w544626 (x u u' : E N) : star (w815918 x u u') = w815918 x u' u := by
  simp only [w815918, star_sub, star_div₀, star_mul', star_pow, w114855]
  ring
theorem w162139 (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : w815918 x v (D u) = ∑ l, w815918 x v (D (Pi.single l 1)) * star (u l) := by
  rw [← w544626, show w815918 x (D u) v = _ from w359431 x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (w544626 x _ v))
theorem v233583 (p : E n → E N) (y w u : E n) : w815918 (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ v208596 p y *ᵥ star u :=
  (w359431 _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (w162139 (p y) _ _ u))
theorem v308409 {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : w815918 (s • x) (s • u + a • x) (s • u' + b • x) = w815918 x u u' := by
  have r := (w210725 x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [w815918, w394187, w043670, w335579, w379877]
  generalize star s = s' at t
  field_simp
  ring
theorem v585129 {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < w815918 x u u := by
  have r := w210725 x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, w530770 x (u + a • x) = 0 := ⟨-(w530770 x u / w530770 x x), by rw [w394187, w335579, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := v308409 one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, w815918, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (w210725 ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem w951490 {M : w427199 n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → w427199 n}
theorem w657422 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem w971404 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((w657422 h).inv d).mul (w657422 fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem w254444 {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => w530770 (a z) (b z)) y) (r : w530770 (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => w387038 (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => w387038 (x₀ z) (x z) (u' z) (u z)) = fun z => w530770 (u' z) (u z) * (w530770 (x₀ z) (x z))⁻¹ - w530770 (x₀ z) (u z) * w530770 (u' z) (x z) * (w530770 (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem w714617 (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => w530770 (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem w583804 (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => w530770 x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem w355347 (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem w789574 (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (v078156 p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem w984237 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => w815918 (p z) (f z) (v078156 p z l)) y := by
  have a := w355347 hp
  have b := w355347 (w789574 hp l)
  refine w254444 (x₀ := p) (x := p) (u := f) (u' := (v078156 p · l)) ?_ (w210725 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨w714617 a a, w714617 a hf⟩, w714617 b a, w714617 b hf⟩
theorem w270251 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => w387038 (p y) (p z) u' (f z)) y := by
  refine w254444 (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (w210725 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨w583804 _ hp, w583804 _ hf⟩, w583804 _ hp, w583804 _ hf⟩
theorem w443581 (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => w530770 (f z) (g z)) L y ∧
    ∀ v, L v = w530770 (fderiv ℂ f y v) (g y) + w530770 (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, w530770, w530770, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem w506723 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    v024928 l (fun z => w530770 (p z) (g z) / w530770 (p z) (p z)) y = w815918 (p y) (g y) (v078156 p y l) ∧
    w044465 l (fun z => w530770 (p z) (g z) / w530770 (p z) (p z)) y = w530770 (p y) (v078156 g y l) / w530770 (p y) (p y) - w530770 (p y) (g y) * w530770 (p y) (v078156 p y l) / w530770 (p y) (p y) ^ 2 := by
  have r := (w210725 p0).ne'
  obtain ⟨A, hA, eA⟩ := w443581 hp hg
  obtain ⟨R, hR, w316332⟩ := w443581 hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => w530770 (p z) (g z) / w530770 (p z) (p z)) y v = w530770 (p y) (g y) * (-(w530770 (p y) (p y) ^ 2)⁻¹ * R v) + (w530770 (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, w316332] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, w379877, w379877, w335579, w335579, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [w815918, v078156]
    linear_combination (w530770 (p y) (g y) * (w530770 (p y) (p y) ^ 2)⁻¹ * (w530770 (fderiv ℂ p y (Pi.single l 1)) (p y) - w530770 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (w530770 (p y) (p y))⁻¹ * (w530770 (p y) (fderiv ℂ g y (Pi.single l 1)) - w530770 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [v078156]
    linear_combination -(w530770 (p y) (g y) * (w530770 (p y) (p y) ^ 2)⁻¹ * (w530770 (fderiv ℂ p y (Pi.single l 1)) (p y) - w530770 (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (w530770 (p y) (p y))⁻¹ * (w530770 (p y) (fderiv ℂ g y (Pi.single l 1)) - w530770 (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem w396367 (hp : AnalyticAt ℂ p y) (j k : Fin n) : v078156 (v078156 p · j) y k = v078156 (v078156 p · k) y j := by
  have e : ∀ j k : Fin n, v078156 (v078156 p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : w566318 p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem v592540 : (v208596 p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => w544626 _ _ _, fun w w579066 => ?_⟩
  have := v585129 (nz h) (u := fderiv ℂ p y (star w)) fun a z => w579066 (star_eq_zero.1 (h.2 a _ z).2)
  rwa [v233583, star_star] at this
theorem v409239 : (v208596 p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (v592540 h).isUnit).ne_zero
theorem w755506 (i j : Fin n) : ContDiffAt ℝ ∞ (v208596 p · i j) y := w984237 h.1 (nz h) (w355347 (w789574 h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, w566318 p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (w657422 (w755506 h)).continuousAt.eventually_ne (v409239 h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* v208596 p z := funext fun l => (map_zero _).symm.trans ((congrArg (w387038 (p z) (p z) (v078156 p z l)) e).symm.trans (w263707 (w210725 b).ne' _ _ t w))
  have w579066 : w = 0 := ((w951490 c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [w579066, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, w579066⟩
theorem v075571 (Y : E n → E N) (w : E n) : w142141 p Y y = w ↔ ∀ u, w815918 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, w815918 (p y) (Y y - fderiv ℂ p y w) (v078156 p y l) = w815918 (p y) (Y y) (v078156 p y l) - (w ᵥ* v208596 p y) l := fun l =>
    (map_sub (w387038 (p y) (p y) (v078156 p y l)) _ _).trans (congrArg (w815918 (p y) (Y y) (v078156 p y l) - ·) (w359431 _ _ _ _ w))
  refine (w951490 (v409239 h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [w162139]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem w512000 (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (w142141 p Y) y := by
  let M : E n → w427199 n := fun z => Matrix.of fun j l => w387038 (p y) (p z) (v078156 p y l) (v078156 p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => w270251 h.1 (nz h) (w789574 h.1 i) _
  have d : (M y).det ≠ 0 := v409239 h
  have a : ContDiffAt ℂ ω (fun z => (fun l => w387038 (p y) (p z) (v078156 p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (w971404 hM d (b := fun z l => w387038 (p y) (p z) (v078156 p y l) (Y z)) fun l => w270251 h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (w657422 hM).continuousAt.eventually_ne d, (w583804 (p y) h.1).continuousAt.eventually_ne (w210725 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((w951490 d _ u).2 (funext fun l => ?_)).trans ((w951490 (v409239 i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact w263707 r _ _ c u
  · rw [e]
    exact w263707 (w210725 (nz i)).ne' _ _ c u
theorem v159054 (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : w566318 p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : v208596 p y = pull (fderiv ℝ τ y) (v208596 p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → w142141 p' Y' (τ y) = fderiv ℝ τ y (w142141 p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun w679729 => (v075571 h' Y' (fderiv ℂ τ y (w142141 p Y y))).2 fun u => ?_⟩
  · have := v233583 p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, v308409 s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, w679729, add_sub_add_comm, ← smul_sub, ← sub_smul, v308409 s0 (nz h)]
    exact (v075571 h Y _).1 rfl u
end w675311.w776185.w214124

namespace w675311.w776185
open w214124
theorem w827393 : w313805 := by
  intro n N p Y y h
  refine ⟨w214124.ev h, v592540 h, (w214124.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(w506723 i.1 (nz i) (w789574 i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (v233583 p y w w).symm, v075571 h Y,
    fun hY => contDiffAt_pi.2 (w971404 (w755506 h) (v409239 h) (b := fun z l => w815918 (p z) (Y z) (v078156 p z l)) (w984237 h.1 (nz h) hY)),
    fun hY => ⟨fun l => (w506723 h.1 (nz h) hY l).1.trans (congrFun ((w951490 (v409239 h) _ _).1 (rfl : w142141 p Y y = _)) l), w512000 h hY⟩, w214124.v159054 h⟩
  · simp only [w250974, div_eq_mul_inv]
    exact (w714617 (w355347 i.1) (w355347 (w789574 i.1 j))).mul ((w714617 (w355347 i.1) (w355347 i.1)).inv (w210725 (nz i)).ne')
  · refine (w506723 i.1 (nz i) (w789574 i.1 j) k).2.trans (Eq.trans ?_ (w506723 i.1 (nz i) (w789574 i.1 k) j).2.symm)
    rw [w396367 i.1 j k, mul_comm]
end w675311.w776185
