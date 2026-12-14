import Mathlib
import P.M33870
import P.M00242
import P.M01772

namespace v648205

namespace w838313

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical Matrix

private noncomputable def w787350 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun v ↦ if v = w₀ then 1 else 2 / (v.mult : ℝ)

private noncomputable def w179437 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 0 else (u.mult : ℝ) / ((w₀ : InfinitePlace K).mult : ℝ)

private noncomputable def v994369 (K : Type*) [Field K] [NumberField K] : InfinitePlace K → ℝ :=
  fun u ↦ if u = w₀ then 1 else 0

private noncomputable def w761580 (K : Type*) [Field K] [NumberField K] :
    Matrix (InfinitePlace K) (InfinitePlace K) ℝ :=
  (1 + Matrix.replicateCol Unit (fun u ↦ 1 - v994369 K u) *
      Matrix.replicateRow Unit (fun u ↦ v994369 K u + w179437 K u)) *
    ((1 + Matrix.replicateCol Unit (fun u ↦ -v994369 K u) * Matrix.replicateRow Unit (w179437 K)) *
      Matrix.diagonal (w787350 K))

private theorem w812796 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u r x : ι → ℝ) :
    (1 + Matrix.replicateCol Unit u * Matrix.replicateRow Unit r) *ᵥ x =
      fun i ↦ x i + u i * (r ⬝ᵥ x) := by
  funext i
  simp [Matrix.add_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, mul_assoc,
    add_mul, Finset.sum_add_distrib, Matrix.one_apply]

private theorem w848155 (x : InfinitePlace K → ℝ) :
    w179437 K ⬝ᵥ (fun u ↦ w787350 K u * x u) =
      2 / ((w₀ : InfinitePlace K).mult : ℝ) * ∑ w : {w : InfinitePlace K // w ≠ w₀}, x w := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.mul_sum]
  simp only [w179437, w787350, ↓reduceIte, zero_mul, zero_add]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [w.2, ↓reduceIte]
  have h1 : ((w : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have h2 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  field_simp

private theorem w464454 : w179437 K ⬝ᵥ v994369 K = 0 := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [w179437, v994369, ↓reduceIte, zero_mul, zero_add]
  exact Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, mul_zero]

private theorem w143932 (y : InfinitePlace K → ℝ) : v994369 K ⬝ᵥ y = y w₀ := by
  rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K)]
  simp only [v994369, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_zero fun w _ ↦ by simp only [w.2, ↓reduceIte, zero_mul], add_zero]

private theorem w974380 (x : InfinitePlace K → ℝ) (v : InfinitePlace K) :
    (w761580 K *ᵥ x) v = x w₀ + w984611 (fun w ↦ x w.1) v := by
  have w375690 : Matrix.diagonal (w787350 K) *ᵥ x = fun u ↦ w787350 K u * x u :=
    funext fun u ↦ Matrix.mulVec_diagonal _ _ _
  rw [w761580, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, w375690,
    w812796, w812796]
  have hb : (fun i ↦ w787350 K i * x i + -v994369 K i * (w179437 K ⬝ᵥ fun u ↦ w787350 K u * x u)) =
      (fun u ↦ w787350 K u * x u) + (-(w179437 K ⬝ᵥ fun u ↦ w787350 K u * x u)) • v994369 K := by
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hd : (fun u ↦ v994369 K u + w179437 K u) = v994369 K + w179437 K := rfl
  rw [hb, hd, add_dotProduct, w143932, dotProduct_add, dotProduct_smul, w464454, w848155 x]
  by_cases w573381 : v = w₀
  · subst w573381
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v994369, w787350, w984611, ↓reduceIte, ↓reduceDIte]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v994369, w787350, w984611, w573381, ↓reduceIte,
      ↓reduceDIte]
    ring


private theorem w904739 : (w761580 K).det =
    (Module.finrank ℚ K : ℝ) * 2 ^ rank K / 2 ^ nrComplexPlaces K := by
  have hm0 : ((w₀ : InfinitePlace K).mult : ℝ) ≠ 0 := mult_coe_ne_zero
  have hn : (Module.finrank ℚ K : ℝ) = ((w₀ : InfinitePlace K).mult : ℝ) +
      ∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← sum_mult_eq, Nat.cast_sum,
      Fintype.sum_eq_add_sum_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀]
  have hp : (2 : ℝ) ^ nrComplexPlaces K = ((w₀ : InfinitePlace K).mult : ℝ) *
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [← Fintype.prod_eq_mul_prod_subtype_ne (fun w : InfinitePlace K ↦ (w.mult : ℝ)) w₀,
      prod_eq_prod_mul_prod]
    simp [nrComplexPlaces]
  have hcard : Fintype.card {w : InfinitePlace K // w ≠ w₀} = rank K := by
    rw [rank, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hP : ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ mult_coe_ne_zero
  have h1 : (fun u ↦ v994369 K u + w179437 K u) ⬝ᵥ (fun u ↦ 1 - v994369 K u) =
      (∑ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ)) /
        ((w₀ : InfinitePlace K).mult : ℝ) := by
    rw [dotProduct, Fintype.sum_eq_add_sum_subtype_ne _ (w₀ : InfinitePlace K), Finset.sum_div]
    simp only [v994369, w179437, ↓reduceIte, sub_self, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [w.2, ↓reduceIte, zero_add, sub_zero, mul_one]
  have h2 : w179437 K ⬝ᵥ (fun u ↦ -v994369 K u) = 0 := by
    rw [show (fun u ↦ -v994369 K u) = -v994369 K from rfl, dotProduct_neg, w464454, neg_zero]
  have h3 : ∏ v, w787350 K v = 2 ^ rank K /
      ∏ w : {w : InfinitePlace K // w ≠ w₀}, ((w : InfinitePlace K).mult : ℝ) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ : InfinitePlace K)]
    have : ∀ w : {w : InfinitePlace K // w ≠ w₀}, w787350 K w = 2 / ((w : InfinitePlace K).mult : ℝ) :=
      fun w ↦ by simp only [w787350, w.2, ↓reduceIte]
    rw [Finset.prod_congr rfl fun w _ ↦ this w]
    simp only [w787350, ↓reduceIte, one_mul]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, hcard]
  rw [w761580, Matrix.det_mul, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow,
    Matrix.det_one_add_replicateCol_mul_replicateRow, Matrix.det_diagonal, h1, h2, h3, hn, hp]
  field_simp
  ring

private theorem w682562 : 0 < (w761580 K).det := by
  have := Module.finrank_pos (R := ℚ) (M := K)
  rw [w904739]
  positivity

private noncomputable def w353400 (K : Type*) [Field K] [NumberField K] :
    (ℝ × logSpace K) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm.prodCongr
    (MeasurableEquiv.refl (logSpace K))).trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : InfinitePlace K ↦ ℝ) (· = w₀)).symm

private theorem w424845 : MeasurePreserving (w353400 K) volume volume := by
  have h1 : MeasurePreserving
      (Prod.map ⇑(MeasurableEquiv.funUnique {w : InfinitePlace K // w = w₀} ℝ).symm id)
      (volume : Measure (ℝ × logSpace K))
      ((Measure.pi fun _ : {w : InfinitePlace K // w = w₀} ↦ (volume : Measure ℝ)).prod
        (Measure.pi fun _ : {w : InfinitePlace K // w ≠ w₀} ↦ (volume : Measure ℝ))) := by
    rw [Measure.volume_eq_prod, ← volume_pi, ← volume_pi]
    exact (volume_preserving_funUnique _ ℝ).symm.prod (MeasurePreserving.id volume)
  have h2 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : InfinitePlace K ↦ (volume : Measure ℝ)) (· = w₀)).symm
  refine h2.comp ?_
  convert h1
  funext p
  rfl

private theorem w208062 (p : ℝ × logSpace K) : w353400 K p w₀ = p.1 := by
  simp [w353400]
  rfl

private theorem w097490 (p : ℝ × logSpace K) :
    (fun w : {w : InfinitePlace K // w ≠ w₀} ↦ w353400 K p w.1) = p.2 := by
  funext w
  simp [w353400, w.2]
  rfl

private noncomputable def w908702 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) →ₗ[ℝ] (InfinitePlace K → ℝ) :=
  Matrix.toLin' (w761580 K)

private theorem w049565 : LinearMap.det (w908702 K) ≠ 0 := by
  rw [w908702, LinearMap.det_toLin']
  exact w682562.ne'

private noncomputable def w000561 (K : Type*) [Field K] [NumberField K] :
    (InfinitePlace K → ℝ) ≃ᵐ (InfinitePlace K → ℝ) :=
  ((w908702 K).equivOfDetNeZero w049565).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv

private theorem w340198 (x : InfinitePlace K → ℝ) : w000561 K x = w761580 K *ᵥ x := rfl

private theorem v378741 (p : ℝ × logSpace K) :
    (fun v ↦ p.1 + w984611 p.2 v) = w000561 K (w353400 K p) := by
  funext v
  rw [w340198, w974380, w208062, w097490]

private theorem w933239 : Measure.map (w000561 K) volume =
    ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) • volume := by
  have := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (volume : Measure (InfinitePlace K → ℝ)) (w049565 (K := K))
  have hpos := w682562 (K := K)
  rw [show ⇑(w000561 K) = ⇑(w908702 K) from rfl, this, w908702, LinearMap.det_toLin',
    abs_of_pos (inv_pos.mpr hpos), w904739, inv_div]

theorem w535737 (h : (InfinitePlace K → ℝ) → ℂ) :
    ∫ p : ℝ × logSpace K, h (fun v ↦ p.1 + w984611 p.2 v) =
      (((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K) : ℝ) : ℂ) * ∫ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + w984611 p.2 v)) =
      fun p ↦ h (w000561 K (w353400 K p)) := funext fun p ↦ by rw [v378741]
  rw [hf, w424845.integral_comp' (fun x ↦ h (w000561 K x)),
    ← integral_map_equiv (w000561 K) h, w933239, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

theorem w463618 (h : (InfinitePlace K → ℝ) → ℂ) :
    Integrable (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + w984611 p.2 v)) ↔ Integrable h := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + w984611 p.2 v)) =
      (h ∘ w000561 K) ∘ w353400 K := funext fun p ↦ by rw [Function.comp_apply, Function.comp_apply, v378741]
  have hc0 : ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) ≠ 0 := by
    have := Module.finrank_pos (R := ℚ) (M := K)
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hf, w424845.integrable_comp_emb (w353400 K).measurableEmbedding,
    ← integrable_map_equiv (w000561 K) h, w933239, integrable_smul_measure hc0 ENNReal.ofReal_ne_top]

theorem w120500 (h : (InfinitePlace K → ℝ) → ENNReal) (hh : Measurable h) :
    ∫⁻ p : ℝ × logSpace K, h (fun v ↦ p.1 + w984611 p.2 v) =
      ENNReal.ofReal ((2 : ℝ) ^ nrComplexPlaces K / (Module.finrank ℚ K * 2 ^ rank K)) * ∫⁻ x, h x := by
  have hf : (fun p : ℝ × logSpace K ↦ h (fun v ↦ p.1 + w984611 p.2 v)) =
      fun p ↦ h (w000561 K (w353400 K p)) := funext fun p ↦ by rw [v378741]
  rw [hf, w424845.lintegral_comp_emb (w353400 K).measurableEmbedding
      (fun x ↦ h (w000561 K x)),
    ← lintegral_map_equiv h (w000561 K), w933239, lintegral_smul_measure, smul_eq_mul]

end w838313

end v648205
