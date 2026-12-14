module
public import P.M53727
import P.M10944
import P.M81645
import P.M81288

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

def w816265.w514595 (W : ℕ → w816265) : Prop := ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ (W i).s, (W i).w c ≤ ε
def w816265.v008408 (W : w816265) (μ : Measure (ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  (Measure.pi fun _ : W.s => μ).map fun ω => ∑ c : W.s, W.w c • ω c

section w403676
open ProbabilityTheory w737548
variable (W : w816265) {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]

private theorem w343426 : Measurable fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c := by
  fun_prop

private theorem w844109 : IsProbabilityMeasure (W.v008408 μ) :=
  (Measure.isProbabilityMeasure_map_iff (w343426 W).aemeasurable).2 inferInstance

private theorem w292617 (h2 : MemLp id 2 μ) : MemLp id 2 (W.v008408 μ) := by
  rw [w816265.v008408, memLp_map_measure_iff aestronglyMeasurable_id (w343426 W).aemeasurable]
  exact memLp_finsetSum _ fun c _ =>
    (h2.comp_measurePreserving (measurePreserving_eval _ c)).const_smul (W.w c)

private theorem w861044 (L : StrongDual ℝ (ℝ × ℝ)) :
    charFunDual (W.v008408 μ) L = ∏ c ∈ W.s, charFun (μ.map L) (W.w c) := by
  rw [charFunDual_apply, w816265.v008408, integral_map (w343426 W).aemeasurable
    (by fun_prop : Continuous fun v => Complex.exp (L v * Complex.I)).aestronglyMeasurable]
  simp_rw [map_sum, map_smul, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod
      (fun (c : W.s) z => Complex.exp (((W.w c • L z : ℝ) : ℂ) * Complex.I)),
    ← Finset.prod_coe_sort W.s]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [charFun_map_eq_charFunDual_smul, charFunDual_apply]
  rfl

private theorem w407514 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ∂μ = 0 := by
  rw [ContinuousLinearMap.integral_comp_id_comm (h2.integrable one_le_two) L, h0, map_zero]

private theorem w436400 (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    ∫ z, L z ^ 2 ∂W.v008408 μ = ∫ z, L z ^ 2 ∂μ := by
  have hS := w343426 W
  have hL : Measurable L := L.continuous.measurable
  have := w844109 W (μ := μ)
  have w918091 : ∫ z, z ∂W.v008408 μ = 0 := by
    rw [w816265.v008408, integral_map (f := fun z => z) hS.aemeasurable aestronglyMeasurable_id,
      integral_finsetSum (f := fun (c : W.s) (ω : W.s → ℝ × ℝ) => W.w c • ω c) _ fun c _ =>
      ((h2.comp_measurePreserving (measurePreserving_eval _ c)).integrable one_le_two).smul (W.w c)]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [← (measurePreserving_eval (fun _ : W.s => μ) c).map_eq,
      integral_map (measurePreserving_eval (fun _ : W.s => μ) c).measurable.aemeasurable
        measurable_id'.aestronglyMeasurable] at h0
    rw [integral_smul, h0, _root_.smul_zero]
  have w147088 : (L ∘ fun ω : W.s → ℝ × ℝ => ∑ c : W.s, W.w c • ω c) =
      ∑ c : W.s, fun ω => W.w c * L (ω c) := by
    funext ω
    simp [Finset.sum_apply]
  have w329077 : Var[L; W.v008408 μ] = Var[L; μ] := by
    rw [w816265.v008408, variance_map hL.aemeasurable hS.aemeasurable, w147088,
      variance_sum_pi fun c : W.s => (w956037 h2 L).const_mul (W.w c)]
    simp_rw [variance_const_mul, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort W.s (fun c => W.w c ^ 2), W.sq, one_mul]
  rw [variance_of_integral_eq_zero hL.aemeasurable (w407514 (w292617 W h2) w918091 L),
    variance_of_integral_eq_zero hL.aemeasurable (w407514 h2 h0 L)] at w329077
  simpa using w329077

private theorem w761231 {W : ℕ → w816265} (hW : w816265.w514595 W) (h2 : MemLp id 2 μ)
    (h0 : ∫ z, z ∂μ = 0) (L : StrongDual ℝ (ℝ × ℝ)) :
    Tendsto (fun i => charFunDual ((W i).v008408 μ) L) atTop (𝓝 (Complex.exp (-((∫ z, L z ^ 2 ∂μ : ℝ) / 2)))) := by
  have hL : Measurable L := L.continuous.measurable
  have : IsProbabilityMeasure (μ.map L) := (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).2 ‹_›
  have w640264 : MemLp id 2 (μ.map L) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).2 (w956037 h2 L)
  have w766647 : ∫ x, x ∂(μ.map L) = 0 :=
    (integral_map (f := fun x : ℝ => x) hL.aemeasurable aestronglyMeasurable_id).trans
      (w407514 h2 h0 L)
  have w573381 : ∫ x, x ^ 2 ∂(μ.map L) = ∫ z, L z ^ 2 ∂μ :=
    integral_map hL.aemeasurable (continuous_pow 2).aestronglyMeasurable
  simp_rw [w861044]
  rw [← w573381]
  exact w782386 (s := fun i => (W i).s) (w := fun i => (W i).w) (fun i => (W i).sq)
    (fun ε hε => (hW ε hε).mono fun i hi c hc => by rw [abs_of_pos ((W i).pos c hc)]; exact hi c hc)
    (fun t => norm_charFun_le_one t) (integral_nonneg fun x => sq_nonneg x)
    (w717598 _ w640264 w766647)

end w403676

theorem w816265.w514595.w767279 {W : ℕ → w816265} (hW : w816265.w514595 W) (μ : Measure (ℝ × ℝ))
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) (h0 : ∫ z, z ∂μ = 0) :
    ∃ p q r : ℝ, p ^ 2 = ∫ z, z.1 ^ 2 ∂μ ∧ p * q = ∫ z, z.1 * z.2 ∂μ ∧ q ^ 2 + r ^ 2 = ∫ z, z.2 ^ 2 ∂μ ∧
      ∀ (f : ℝ × ℝ → ℝ) (C : ℝ), Continuous f → (∀ z, |f z| ≤ C * (1 + ‖z‖)) →
        Tendsto (fun i => ∫ z, f z ∂(W i).v008408 μ) atTop (𝓝 (∫ z, f (p * z.1, q * z.1 + r * z.2)
          ∂(ProbabilityTheory.gaussianReal 0 1).prod (ProbabilityTheory.gaussianReal 0 1))) := by
  obtain ⟨p, q, r, hp, hpq, hqr⟩ := w737548.w840840 fun s t => by
    rw [← w737548.w985742 h2 s t]
    exact integral_nonneg fun z => sq_nonneg _
  refine ⟨p, q, r, hp, hpq, hqr, fun f C hf hC => ?_⟩
  have := fun i => w844109 (W i) (μ := μ)
  have w954715 : ∀ L : StrongDual ℝ (ℝ × ℝ), ∫ z, L z ^ 2 ∂μ =
      (L (1, 0) * p + L (0, 1) * q) ^ 2 + (L (0, 1) * r) ^ 2 := fun L => by
    rw [show (fun z => L z ^ 2) = _ from funext fun z => by rw [w737548.w139033 L z],
      w737548.w985742 h2, ← hp, ← hpq, ← hqr]
    ring
  have w492371 := w737548.w477595 (ν := fun i => (W i).v008408 μ)
    (w366876 := w737548.w010032 p q r) fun L => by
      rw [w737548.w558694, ← w954715 L]
      exact w761231 hW h2 h0 L
  rw [← w737548.w795232 p q r hf]
  refine w737548.w356364 w492371 hf
    (fun i => w737548.w591745 (w292617 (W i) h2) hf hC)
    (w737548.w591745 (w737548.w686553 p q r) hf hC)
    (B := 2 * C ^ 2 * (1 + (∫ z, z.1 ^ 2 ∂μ + ∫ z, z.2 ^ 2 ∂μ))) fun i => ?_
  have h1 := w436400 (W i) h2 h0 (.fst ℝ ℝ ℝ)
  have h2' := w436400 (W i) h2 h0 (.snd ℝ ℝ ℝ)
  simp at h1 h2'
  simpa [h1, h2'] using w737548.w899297 (w292617 (W i) h2) hf hC

end w357961
