module
public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology BoundedContinuousFunction
noncomputable section
namespace w357961.w737548

section w363609
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ν : ℕ → Measure E} {w366876 : Measure E}
  [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure w366876]

theorem w477595
    (h : ∀ L : StrongDual ℝ E, Tendsto (fun i => charFunDual (ν i) L) atTop (𝓝 (charFunDual w366876 L)))
    (g : E →ᵇ ℝ) : Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂w366876)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : E →L[ℝ] F := (toEuclidean : E ≃L[ℝ] F)
  have he : Measurable e := e.continuous.measurable
  have hp : ∀ ρ : Measure E, IsProbabilityMeasure ρ → IsProbabilityMeasure (ρ.map e) :=
    fun ρ _ => (Measure.isProbabilityMeasure_map_iff he.aemeasurable).2 ‹_›
  let μ : ℕ → ProbabilityMeasure F := fun i => ⟨(ν i).map e, hp _ inferInstance⟩
  have hμ : Tendsto μ atTop (𝓝 ⟨w366876.map e, hp _ inferInstance⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
    simpa only [μ, ProbabilityMeasure.coe_mk, charFun_eq_charFunDual_toDualMap, charFunDual_map]
      using h _
  have key := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (g.compContinuous ⟨_, (toEuclidean : E ≃L[ℝ] F).symm.continuous⟩)
  simp only [μ, ProbabilityMeasure.coe_mk] at key
  rw [integral_map he.aemeasurable (by fun_prop), funext fun i => integral_map he.aemeasurable
    (by fun_prop)] at key
  simpa [e, BoundedContinuousFunction.compContinuous_apply] using key

end w363609

section w726184

def v036057 (R a : ℝ) : ℝ := max (-R) (min R a)

theorem w753174 {R : ℝ} (hR : 0 ≤ R) (a : ℝ) : |v036057 R a| ≤ R :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem w856578 {R : ℝ} (hR : 0 < R) (a : ℝ) : |a - v036057 R a| ≤ a ^ 2 / R := by
  rw [le_div_iff₀ hR]; unfold v036057
  rcases le_or_gt a R with h | h
  · rw [min_eq_right h]; rcases le_or_gt (-R) a with h' | h'
    · simp [max_eq_right h']; positivity
    · rw [max_eq_left h'.le, abs_of_neg (by linarith)]; nlinarith
  · rw [min_eq_left h.le, max_eq_right (by linarith), abs_of_pos (by linarith)]; nlinarith

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] {f : E → ℝ}

def w514195 (hf : Continuous f) {R : ℝ} (hR : 0 ≤ R) : E →ᵇ ℝ :=
  ofNormedAddCommGroup (fun z => v036057 R (f z)) (continuous_const.max (continuous_const.min hf)) R
    fun z => w753174 hR (f z)

theorem w384005 (hf : Continuous f) {R : ℝ} (hR : 0 < R) (ρ : Measure E)
    [IsProbabilityMeasure ρ] (h2 : MemLp f 2 ρ) :
    |∫ z, f z ∂ρ - ∫ z, w514195 hf hR.le z ∂ρ| ≤ (∫ z, f z ^ 2 ∂ρ) / R := by
  have hi := h2.integrable one_le_two; have hc := (w514195 hf hR.le).integrable ρ
  rw [← integral_sub hi hc, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono (hi.sub hc).abs
    (h2.integrable_sq.div_const R) fun z => w856578 hR (f z))

theorem w356364 {ν : ℕ → Measure E} {w366876 : Measure E}
    [∀ i, IsProbabilityMeasure (ν i)] [IsProbabilityMeasure w366876]
    (hw : ∀ g : E →ᵇ ℝ, Tendsto (fun i => ∫ z, g z ∂ν i) atTop (𝓝 (∫ z, g z ∂w366876)))
    (hf : Continuous f) (h2 : ∀ i, MemLp f 2 (ν i)) (w497773 : MemLp f 2 w366876) {B : ℝ}
    (hB : ∀ i, ∫ z, f z ^ 2 ∂ν i ≤ B) : Tendsto (fun i => ∫ z, f z ∂ν i) atTop (𝓝 (∫ z, f z
        ∂w366876)) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set C := |B| + ∫ z, f z ^ 2 ∂w366876 + 1
  have h0 : 0 ≤ ∫ z, f z ^ 2 ∂w366876 := integral_nonneg fun z => sq_nonneg (f z)
  have hC : 0 < C := by linarith [abs_nonneg B]
  have hR : 0 < 3 * C / ε := by positivity
  have w784561 : C / (3 * C / ε) = ε / 3 := by field_simp
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hw (w514195 hf hR.le)) (ε / 3) (by positivity)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := w384005 hf hR (ν i) (h2 i)
  have h3 := w384005 hf hR w366876 w497773
  have w747348 : (∫ z, f z ^ 2 ∂ν i) / (3 * C / ε) ≤ ε / 3 :=
    w784561 ▸ div_le_div_of_nonneg_right (by linarith [hB i, le_abs_self B]) hR.le
  have w462446 : (∫ z, f z ^ 2 ∂w366876) / (3 * C / ε) ≤ ε / 3 :=
    w784561 ▸ div_le_div_of_nonneg_right (by linarith [abs_nonneg B]) hR.le
  rw [abs_le] at h1 h3; have h4 := hN i hi; rw [Real.dist_eq, abs_lt] at h4 ⊢
  constructor <;> linarith [h1.1, h1.2, h3.1, h3.2, h4.1, h4.2]

end w726184

end w357961.w737548
