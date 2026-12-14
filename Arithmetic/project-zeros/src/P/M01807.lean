module
public import P.M78890
public import P.M11322
@[expose] public section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.v878938

theorem w404325 (v : ℝ≥0) : ∫ t, t ^ 2 ∂gaussianReal 0 v = v := by
  have e := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral aemeasurable_id', integral_id_gaussianReal] at e
  simpa using e
theorem w144996 (σ : ℝ) :
    gaussianReal 0 (σ ^ 2).toNNReal = (gaussianReal 0 1).map (σ * ·) := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  ext
  simp [sq_nonneg]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
section One
variable {X : Ω → ℝ} {v : ℝ≥0} (hX : Measurable X) (h : μ.map X = gaussianReal 0 v)
include hX h
theorem v554432 : MemLp X 2 μ := by
  have e := memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  rw [← h, memLp_map_measure_iff (by fun_prop) hX.aemeasurable] at e
  exact e
theorem w691042 : ∫ ω, X ω ^ 2 ∂μ = v := by
  rw [← w404325, ← h, integral_map hX.aemeasurable (by fun_prop)]
theorem w413691 (t : ℝ) : Integrable (fun ω => Real.exp (t * X ω)) μ := by
  have e := integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  rw [← h, integrable_map_measure (by fun_prop) hX.aemeasurable] at e
  exact e
theorem v300845 : ∫ ω, Real.exp (X ω) ∂μ = Real.exp ((∫ ω, X ω ^ 2 ∂μ) / 2) := by
  have e := integral_map (μ := μ) hX.aemeasurable (f := Real.exp) (by fun_prop)
  rw [h] at e
  rw [v878938.w691042 hX h, ← e]
  simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) 1
end One
theorem w950330 {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ} (h : ∀ i, MemLp (X i) 2 μ)
    (c : ι → ℝ) :
    ∫ ω, (∑ i, c i * X i ω) ^ 2 ∂μ = ∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ := by
  have int : ∀ i k, Integrable (fun ω => c i * X i ω * (c k * X k ω)) μ :=
    fun i k => ((h i).const_mul (c i)).integrable_mul ((h k).const_mul (c k))
  simp_rw [sq, Finset.sum_mul_sum, ← integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun k _ => int i k).trans ?_
  exact Finset.sum_congr rfl fun k _ => by congr 1; funext ω; ring

theorem w821310 (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (h : ∀ a b : ℝ≥0, ∃ v : ℝ≥0, ν.map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v)
    (s t : ℝ) :
    ∃ v : ℝ≥0, ν.map (fun p => s * p.1 + t * p.2) = gaussianReal 0 v := by
  have w766448 : ∀ a b : ℝ, Measurable fun p : ℝ × ℝ => a * p.1 + b * p.2 := fun a b => by fun_prop
  have law : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      ∃ v : ℝ≥0, ν.map (fun p => a * p.1 + b * p.2) = gaussianReal 0 v := fun a b ha hb => by
    simpa [ha, hb] using h a.toNNReal b.toNNReal
  have all : w774012 ν := w536217
    (fun τ => (law 1 0 zero_le_one le_rfl).elim fun _ w573381 => by
      simpa using v878938.w413691 (w766448 1 0) w573381 τ)
    (fun τ => (law 0 1 le_rfl zero_le_one).elim fun _ w573381 => by
      simpa using v878938.w413691 (w766448 0 1) w573381 τ)
  have mem : ∀ i : Fin 2, MemLp (![Prod.fst, Prod.snd] i : ℝ × ℝ → ℝ) 2 ν := by
    intro i
    fin_cases i
    · simpa using (law 1 0 zero_le_one le_rfl).elim fun _ w573381 => v878938.v554432 (w766448 1 0) w573381
    · simpa using (law 0 1 le_rfl zero_le_one).elim fun _ w573381 => v878938.v554432 (w766448 0 1) w573381
  have w098123 : ∀ a b : ℝ, ∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν = a * a * ∫ p, p.1 * p.1 ∂ν
      + a * b * ∫ p, p.1 * p.2 ∂ν + (b * a * ∫ p, p.2 * p.1 ∂ν + b * b * ∫ p, p.2 * p.2 ∂ν) :=
    fun a b => by simpa [Fin.sum_univ_two] using w950330 mem ![a, b]
  have w016255 : ∀ a > 0, ∀ b > 0,
      w953428 ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := fun a ha b hb =>
    (law a b ha.le hb.le).elim fun _ w573381 => v878938.v300845 (w766448 a b) w573381
  have w762344 : ∀ a b, w953428 ν a b = Real.exp ((∫ p, (a * p.1 + b * p.2) ^ 2 ∂ν) / 2) := by
    intro a b
    have w305471 : ∀ u : ℝ, ∀ᶠ τ in 𝓝 (0 : ℝ), 0 < 1 + τ * u := fun u =>
      (by fun_prop : Continuous fun τ : ℝ => 1 + τ * u).continuousAt.eventually
        (lt_mem_nhds (by simp))
    have eq := (all.w578876 (a - 1) (b - 1)).eq_of_eventuallyEq
      (fun τ _ => by simp only [w098123]; fun_prop) (z₀ := 0)
      (((w305471 (a - 1)).and (w305471 (b - 1))).mono fun τ hτ => w016255 _ hτ.1 _ hτ.2)
    simpa using congrFun eq 1
  refine ⟨(∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal, ?_⟩
  have e := w863170 (μ' := gaussianReal 0 (∫ p, (s * p.1 + t * p.2) ^ 2 ∂ν).toNNReal)
    (w766448 s t) measurable_id (fun τ => by simpa only [mul_add, mul_assoc] using all (τ * s) (τ * t))
    (funext fun τ => ?_)
  · rwa [Measure.map_id] at e
  have ev := w762344 (τ * s) (τ * t)
  simp only [w953428, w098123] at ev
  rw [mgf_id_gaussianReal, Real.coe_toNNReal _ (integral_nonneg fun p => sq_nonneg _), w098123]
  simp only [mgf, mul_add, ← mul_assoc, ev]
  congr 1
  ring

variable [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι] {X : ι → Ω → ℝ}
  (hX : ∀ i, Measurable (X i))
  (h : ∀ a : ι → ℝ≥0, ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, (a i : ℝ) * X i ω) = gaussianReal 0 v)
include hX h
theorem w776436 (c : ι → ℝ) :
    ∃ v : ℝ≥0, μ.map (fun ω => ∑ i, c i * X i ω) = gaussianReal 0 v := by
  let P : Ω → ℝ × ℝ := fun ω =>
    (∑ i, ((c i).toNNReal : ℝ) * X i ω, ∑ i, ((-c i).toNNReal : ℝ) * X i ω)
  have w717005 : Measurable P := by fun_prop
  have cone : ∀ a b : ℝ≥0, ∃ v : ℝ≥0,
      (μ.map P).map (fun p => (a : ℝ) * p.1 + b * p.2) = gaussianReal 0 v := fun a b => by
    obtain ⟨v, w573381⟩ := h fun i => a * (c i).toNNReal + b * (-c i).toNNReal
    refine ⟨v, ?_⟩
    rw [Measure.map_map (by fun_prop) w717005, ← w573381]
    congr 1; funext ω
    simp only [Function.comp_apply, P, NNReal.coe_add, NNReal.coe_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, add_mul, mul_assoc]
  obtain ⟨v, w573381⟩ := w821310 (μ.map P) cone 1 (-1)
  refine ⟨v, ?_⟩
  rw [← w573381, Measure.map_map (by fun_prop) w717005]
  congr 1; funext ω
  simp only [Function.comp_apply, P, one_mul, neg_one_mul, ← sub_eq_add_neg,
    ← Finset.sum_sub_distrib, ← sub_mul, Real.coe_toNNReal', max_zero_sub_max_neg_zero_eq_self]
theorem w946560 (c : ι → ℝ) : μ.map (fun ω => ∑ i, c i * X i ω) =
    gaussianReal 0 (∑ i, ∑ k, c i * c k * ∫ ω, X i ω * X k ω ∂μ).toNNReal := by
  classical
  have mem : ∀ i, MemLp (X i) 2 μ := fun i => by
    obtain ⟨w, hw⟩ := w776436 hX h (Pi.single i 1)
    simpa [Pi.single_apply] using v878938.v554432 (by fun_prop) hw
  obtain ⟨v, w573381⟩ := w776436 hX h c
  rw [w573381, ← w950330 mem, v878938.w691042 (by fun_prop) w573381, Real.toNNReal_coe]
end w357961.w560388.v878938
