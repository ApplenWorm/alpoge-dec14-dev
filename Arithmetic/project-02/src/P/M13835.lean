import P.M57609

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

namespace w439130.w873140

open w357961.w560388.w779380 (w733344)

variable {B : Type} [Fintype B]

private theorem w008679 (j : B → ℕ) (κ : ℝ) (β : B) :
    HasLaw (fun ω : w357961.w560388.w779380.v080436 B => (ω β).1)
      (gaussianReal 0 ((j β + 1) * κ).toNNReal) (w733344 j κ) := by
  refine ⟨(measurable_pi_apply β).fst.aemeasurable, ?_⟩
  have hmp := measurePreserving_eval
    (fun β : B => (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod
      (gaussianReal 0 ((j β + 1) * κ).toNNReal)) β
  have hcomp : (fun ω : w357961.w560388.w779380.v080436 B => (ω β).1) =
      Prod.fst ∘ fun ω : w357961.w560388.w779380.v080436 B => ω β := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply β)]
  unfold w733344
  rw [hmp.map_eq, Measure.map_fst_prod]
  simp

private theorem w198018 (j : B → ℕ) (κ : ℝ) (T : Finset B) :
    HasLaw (fun ω : w357961.w560388.w779380.v080436 B => ∑ β ∈ T, (ω β).1)
      (gaussianReal 0 (∑ β ∈ T, ((j β + 1) * κ).toNNReal)) (w733344 j κ) := by
  classical
  have w300820 : IsProbabilityMeasure (w733344 j κ) := by unfold w733344; infer_instance
  have hind : iIndepFun (fun β (ω : w357961.w560388.w779380.v080436 B) => (ω β).1) (w733344 j κ) := by
    unfold w733344
    exact iIndepFun_pi (X := fun _ (u : ℝ × ℝ) => u.1) fun _ => measurable_fst.aemeasurable
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact hasLaw_dirac_of_ae_eq (.of_forall fun _ => rfl)
  | insert β T hβ ih =>
    have hsum : (fun ω : w357961.w560388.w779380.v080436 B => ∑ γ ∈ insert β T, (ω γ).1) =
        (fun ω : w357961.w560388.w779380.v080436 B => (ω β).1) +
          fun ω : w357961.w560388.w779380.v080436 B => ∑ γ ∈ T, (ω γ).1 := by
      funext ω
      simp [Finset.sum_insert hβ]
    have hindep : IndepFun (fun ω : w357961.w560388.w779380.v080436 B => (ω β).1)
        (fun ω : w357961.w560388.w779380.v080436 B => ∑ γ ∈ T, (ω γ).1) (w733344 j κ) := by
      have h := (hind.indepFun_finsetSum_of_notMem
        (fun γ => (measurable_pi_apply γ).fst) hβ).symm
      convert h using 1
      funext ω
      simp [Finset.sum_apply]
    have w428092 := gaussianReal_add_gaussianReal_of_indepFun hindep (w008679 j κ β) ih
    rw [hsum, Finset.sum_insert hβ]
    refine ⟨by fun_prop, ?_⟩
    simpa using w428092

private theorem w527434 {v : ℝ≥0} (w573381 : v ≠ 0) (c w : ℝ) (hw : 0 ≤ w) :
    (gaussianReal 0 v).real (Set.Icc c (c + w)) ≤ (√(2 * Real.pi * v))⁻¹ * w := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ w573381,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc
      fun x _ => gaussianPDFReal_nonneg _ _ x)]
  have hbound : ∀ x ∈ Set.Icc c (c + w), ‖gaussianPDFReal 0 v x‖ ≤ (√(2 * Real.pi * v))⁻¹ := by
    intro x _
    rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ x), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Icc_lt_top hbound
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  simpa using (le_abs_self _).trans h

theorem w837317 : w735663 := by
  intro B _ j σ c w T hσ hw hT
  obtain ⟨β₀, hβ₀⟩ := hT
  set V : ℝ≥0 := ∑ β ∈ T, ((j β + 1) * σ ^ 2).toNNReal with w885043
  have w194465 : σ ^ 2 ≤ (V : ℝ) := by
    have h₁ : ((j β₀ + 1) * σ ^ 2).toNNReal ≤ V :=
      Finset.single_le_sum (f := fun β => ((j β + 1) * σ ^ 2).toNNReal)
        (fun _ _ => zero_le) hβ₀
    have h₂ : σ ^ 2 ≤ (((j β₀ + 1) * σ ^ 2).toNNReal : ℝ) := by
      rw [Real.coe_toNNReal _ (by positivity)]
      nlinarith [sq_nonneg σ, (Nat.cast_nonneg (j β₀) : (0 : ℝ) ≤ j β₀)]
    exact h₂.trans (by exact_mod_cast h₁)
  have hV : V ≠ 0 := by
    intro h0
    have : σ ^ 2 ≤ 0 := by simpa [h0] using w194465
    nlinarith [sq_pos_of_pos hσ]
  have w451795 := (w198018 j (σ ^ 2) T).measureReal_eq
    (p := fun x => c ≤ x ∧ x ≤ c + w) measurableSet_Icc
  rw [w451795]
  refine (w527434 hV c w hw).trans ?_
  have hsq : 5 / 2 * σ ≤ √(2 * Real.pi * V) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [Real.pi_gt_d2, sq_nonneg σ]
  have hpos : 0 < 5 / 2 * σ := by positivity
  have hinv : (√(2 * Real.pi * V))⁻¹ ≤ 2 / 5 / σ := by
    rw [show 2 / 5 / σ = (5 / 2 * σ)⁻¹ by field_simp]
    exact inv_anti₀ hpos hsq
  calc (√(2 * Real.pi * V))⁻¹ * w ≤ 2 / 5 / σ * w := mul_le_mul_of_nonneg_right hinv hw
    _ = 2 / 5 * w / σ := by ring

end w439130.w873140
