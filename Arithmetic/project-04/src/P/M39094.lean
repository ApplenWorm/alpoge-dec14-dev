import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w258894

open w772194 Complex
open scoped ComplexConjugate ContDiff

section Linear
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def v231836 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v - I * L (I • v)) / 2

def w263080 (L : E →L[ℝ] ℂ) (v : E) : ℂ := (L v + I * L (I • v)) / 2

theorem w346285 (c : ℂ) (v : E) : c • v = c.re • v + c.im • (I • v) := by
  conv_lhs => rw [← Complex.re_add_im c]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

theorem w677185 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (c • v) = c.re * L v + c.im * L (I • v) := by
  rw [w346285, map_add, L.map_smul, L.map_smul, Complex.real_smul, Complex.real_smul]

theorem w625068 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) :
    L (I • c • v) = c.re * L (I • v) - c.im * L v := by
  rw [smul_comm I c v, w677185, smul_smul, I_mul_I, neg_smul, one_smul, map_neg]
  ring

theorem w108086 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : v231836 L (c • v) = c * v231836 L v := by
  unfold v231836
  rw [w625068, w677185]
  have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
  linear_combination (-((L v - I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem w287085 (L : E →L[ℝ] ℂ) (c : ℂ) (v : E) : w263080 L (c • v) = conj c * w263080 L v := by
  unfold w263080
  rw [w625068, w677185]
  have hc : conj c = c.re - c.im * I := by apply Complex.ext <;> simp
  linear_combination (-((L v + I * L (I • v)) / 2)) * hc + (c.im * L (I • v) / 2) * I_sq

theorem w748377 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    v231836 L (∑ i ∈ s, w i) = ∑ i ∈ s, v231836 L (w i) := by
  unfold v231836
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]

theorem w067840 {ι : Type} (s : Finset ι) (L : E →L[ℝ] ℂ) (w : ι → E) :
    w263080 L (∑ i ∈ s, w i) = ∑ i ∈ s, w263080 L (w i) := by
  unfold w263080
  rw [Finset.smul_sum, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]

theorem w069188 (f : E → ℝ) (y : E) :
    fderiv ℝ (fun z => (f z : ℂ)) y = ofRealCLM.comp (fderiv ℝ f y) := by
  by_cases hf : DifferentiableAt ℝ f y
  · have h := (ofRealCLM.hasFDerivAt (x := f y)).comp y hf.hasFDerivAt
    have e : (⇑ofRealCLM ∘ f) = fun z => (f z : ℂ) := by funext z; simp
    rw [e] at h
    exact h.fderiv
  · have h : ¬ DifferentiableAt ℝ (fun z => (f z : ℂ)) y := by
      intro h'
      apply hf
      have h2 := reCLM.differentiableAt.comp y h'
      have e : (⇑reCLM ∘ fun z => (f z : ℂ)) = f := by funext z; simp
      rwa [e] at h2
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt hf,
      ContinuousLinearMap.comp_zero]

end Linear

variable {n : ℕ}

theorem w546601 (v : v506607 n) : v = ∑ j, v j • w984732 j := by
  ext k
  simp [w984732, Pi.single_apply]

theorem v812463 (g : v506607 n → ℂ) (y v : v506607 n) :
    v809484 g y v = ∑ j, v j * v809484 g y (w984732 j) ∧ w117638 g y v = v908891 (w466165 g y) v := by
  constructor
  · show v231836 (fderiv ℝ g y) v = ∑ j, v j * v231836 (fderiv ℝ g y) (w984732 j)
    conv_lhs => rw [w546601 v]
    rw [w748377]
    exact Finset.sum_congr rfl fun j _ => w108086 _ _ _
  · show w263080 (fderiv ℝ g y) v = ∑ j, w263080 (fderiv ℝ g y) (w984732 j) * conj (v j)
    conv_lhs => rw [w546601 v]
    rw [w067840]
    exact Finset.sum_congr rfl fun j _ => by rw [w287085, mul_comm]

theorem star (g : v506607 n → ℂ) (y v : v506607 n) :
    v809484 (fun z => conj (g z)) y v = conj (w117638 g y v) ∧
      w117638 (fun z => conj (g z)) y v = conj (v809484 g y v) := by
  have e : (fun z => conj (g z)) = ⇑conjCLE ∘ g := by funext z; simp
  have hfd : fderiv ℝ (fun z => conj (g z)) y = (conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g y) := by
    rw [e, ContinuousLinearEquiv.comp_fderiv]
  simp only [v809484, w117638, hfd, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    conjCLE_apply, map_div₀, map_add, map_sub, map_mul, conj_I, map_ofNat]
  constructor <;> ring

theorem ring (f g : v506607 n → ℂ) (y v : v506607 n) (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) :
    v809484 (fun z => f z + g z) y v = v809484 f y v + v809484 g y v ∧
      w117638 (fun z => f z + g z) y v = w117638 f y v + w117638 g y v ∧
      v809484 (fun z => f z - g z) y v = v809484 f y v - v809484 g y v ∧
      w117638 (fun z => f z - g z) y v = w117638 f y v - w117638 g y v ∧
      v809484 (fun z => f z * g z) y v = f y * v809484 g y v + v809484 f y v * g y ∧
      w117638 (fun z => f z * g z) y v = f y * w117638 g y v + w117638 f y v * g y := by
  have ha : fderiv ℝ (fun z => f z + g z) y = fderiv ℝ f y + fderiv ℝ g y := fderiv_add hf hg
  have hs : fderiv ℝ (fun z => f z - g z) y = fderiv ℝ f y - fderiv ℝ g y := fderiv_sub hf hg
  have hm : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y :=
    fderiv_mul hf hg
  simp only [v809484, w117638, ha, hs, hm, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem w437775 (g : v506607 n → ℂ) (y : v506607 n) :
    w466165 g y = 0 ↔ ∀ v, fderiv ℝ g y (I • v) = I * fderiv ℝ g y v := by
  constructor
  · intro h v
    have h1 : w117638 g y v = 0 := by
      rw [(v812463 g y v).2, h]
      simp [v908891]
    simp only [w117638] at h1
    linear_combination (-2 * I) * h1 + fderiv ℝ g y (I • v) * I_sq
  · intro h
    funext j
    simp only [w466165, w117638, h, Pi.zero_apply]
    linear_combination (fderiv ℝ g y (w984732 j) / 2) * I_sq

theorem w499379 (g : v506607 n → ℂ) (y : v506607 n) (hg : DifferentiableAt ℝ g y) :
    DifferentiableAt ℂ g y ↔ w466165 g y = 0 := by
  rw [differentiableAt_iff_restrictScalars ℝ hg, w437775]
  constructor
  · rintro ⟨g', hg'⟩ v
    rw [← hg']
    simp only [ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  · intro h
    have w387345 : ∀ (c : ℂ) (v : v506607 n),
        fderiv ℝ g y (c • v) = (RingHom.id ℂ) c • fderiv ℝ g y v := by
      intro c v
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [w677185, h]
      have hc : c = c.re + c.im * I := (Complex.re_add_im c).symm
      linear_combination (-(fderiv ℝ g y v)) * hc
    let g' : v506607 n →L[ℂ] ℂ :=
      { toFun := fderiv ℝ g y
        map_add' := (fderiv ℝ g y).map_add
        map_smul' := w387345
        cont := (fderiv ℝ g y).continuous }
    exact ⟨g', by ext v; rfl⟩

theorem v113546 (h : ℂ → ℂ) (l : v506607 n → ℂ) (y v : v506607 n) (hh : DifferentiableAt ℝ h (l y))
    (hl : DifferentiableAt ℂ l y) :
    w117638 (fun z => h (l z)) y v = w117638 h (l y) 1 * conj (fderiv ℂ l y v) := by
  have w633280 : DifferentiableAt ℝ l y := hl.restrictScalars ℝ
  have hc : fderiv ℝ (fun z => h (l z)) y = (fderiv ℝ h (l y)).comp (fderiv ℝ l y) :=
    fderiv_comp y hh w633280
  have hr : fderiv ℝ l y = (fderiv ℂ l y).restrictScalars ℝ := hl.fderiv_restrictScalars ℝ
  have h1 : fderiv ℝ l y v = fderiv ℂ l y v := by rw [hr]; rfl
  have h2 : fderiv ℝ l y (I • v) = I * fderiv ℂ l y v := by
    rw [hr, ContinuousLinearMap.coe_restrictScalars', map_smul, smul_eq_mul]
  have h3 : w117638 (fun z => h (l z)) y v = w263080 (fderiv ℝ h (l y)) (fderiv ℂ l y v) := by
    simp only [w117638, w263080, hc, ContinuousLinearMap.comp_apply, h1, h2, smul_eq_mul]
  have h4 := w287085 (fderiv ℝ h (l y)) (fderiv ℂ l y v) 1
  simp only [smul_eq_mul, mul_one] at h4
  rw [h3, h4, mul_comm]
  rfl

theorem v029958 (χ : ℝ → ℝ) (f : v506607 n → ℝ) (y v : v506607 n) (hf : DifferentiableAt ℝ f y)
    (hχ : DifferentiableAt ℝ χ (f y)) :
    w302613 (fun z => χ (f z)) y v = (deriv χ (f y) : ℝ) * w302613 f y v := by
  have hd : fderiv ℝ (fun z => χ (f z)) y = deriv χ (f y) • fderiv ℝ f y :=
    (hχ.hasDerivAt.comp_hasFDerivAt y hf.hasFDerivAt).fderiv
  simp only [w302613, v809484, w069188, hd, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ofRealCLM_apply, ofReal_mul]
  ring

theorem w849451 (f : v506607 n → ℝ) (y v : v506607 n) :
    ‖w302613 f y v‖ ≤ ‖fderiv ℝ f y‖ * ‖v‖ := by
  set D := fderiv ℝ f y
  have ha : |D v| ≤ ‖D‖ * ‖v‖ := by simpa [Real.norm_eq_abs] using D.le_opNorm v
  have hb : |D (I • v)| ≤ ‖D‖ * ‖v‖ := by
    have h := D.le_opNorm (I • v)
    rwa [norm_smul, Complex.norm_I, one_mul, Real.norm_eq_abs] at h
  have e : w302613 f y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    simp only [w302613, v809484, w069188, ContinuousLinearMap.comp_apply, ofRealCLM_apply, D]
  rw [e, norm_div]
  have h2 : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2]
  have h3 : ‖(D v : ℂ) - I * (D (I • v) : ℂ)‖ ≤ |D v| + |D (I • v)| := by
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

theorem w256754 (v a : v506607 n) : ‖v908891 v a‖ ^ 2 ≤ w142498 v * w142498 a := by
  unfold v908891 w142498
  have h1 : ‖∑ j, v j * conj (a j)‖ ≤ ∑ j, ‖v j‖ * ‖a j‖ :=
    (norm_sum_le _ _).trans
      (le_of_eq (Finset.sum_congr rfl fun j _ => by rw [norm_mul, Complex.norm_conj]))
  calc ‖∑ j, v j * conj (a j)‖ ^ 2 ≤ (∑ j, ‖v j‖ * ‖a j‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem w058091 (v : v506607 n) : ‖v‖ ^ 2 ≤ w142498 v := by
  have hs : 0 ≤ w142498 v := Finset.sum_nonneg fun j _ => by positivity
  have h : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity)
      (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = w142498 v := Real.sq_sqrt hs

theorem w089014 (v : v506607 n) : w142498 v ≤ n * ‖v‖ ^ 2 := by
  calc w142498 v = ∑ j, ‖v j‖ ^ 2 := rfl
    _ ≤ ∑ _j : Fin n, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v j) 2
    _ = n * ‖v‖ ^ 2 := by simp

theorem v275329 (g : v506607 n → ℂ) (y v : v506607 n) (hg : ContDiffAt ℝ ∞ g y) :
    ContDiffAt ℝ ∞ (fun z => v809484 g z v) y ∧ ContDiffAt ℝ ∞ (fun z => w117638 g z v) y := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ g) y := hg.fderiv_right (m := ∞) (by simp)
  have h1 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z v) y := hd.clm_apply contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ g z (I • v)) y := hd.clm_apply contDiffAt_const
  exact ⟨(h1.sub (contDiffAt_const.mul h2)).div_const 2,
    (h1.add (contDiffAt_const.mul h2)).div_const 2⟩

end w258894

theorem w258894 : v825168 where
  coords := fun _ g y v => w258894.v812463 g y v
  star := fun _ g y v => w258894.star g y v
  ring := fun _ f g y v hf hg => w258894.ring f g y v hf hg
  w499379 := fun _ g y hg => w258894.w499379 g y hg
  chain := fun _ h l y v hh hl => w258894.v113546 h l y v hh hl
  real := fun _ χ f y v hf hχ => w258894.v029958 χ f y v hf hχ
  bound := fun _ f y v a => ⟨w258894.w849451 f y v, w258894.w256754 v a,
    w258894.w058091 v, w258894.w089014 v⟩
  smooth := fun _ g y v hg => w258894.v275329 g y v hg

end w439130.w705092.v651840
