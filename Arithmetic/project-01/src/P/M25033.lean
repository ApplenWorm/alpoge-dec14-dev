module

public import P.M74252
public import Mathlib.Analysis.Fourier.AddCircleMulti

noncomputable section

namespace w439130.w611278

open UnitAddTorus MeasureTheory

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private theorem w746633 {ι : Type} [Fintype ι] (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i => (t i : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (n i : ℝ) * t i : ℝ) : ℂ)) := by
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

public theorem w342018 : w744976 := by
  classical
  intro ι _ c hc h
  have hs : Summable (fun n => c n • mFourier n) := by
    refine Summable.of_norm ?_
    simpa [norm_smul, mFourier_norm] using hc
  have hF : ∑' n, c n • mFourier n = 0 := by
    ext x
    obtain ⟨t, rfl⟩ : ∃ t : ι → ℝ, (fun i => (t i : UnitAddCircle)) = x :=
      ⟨fun i => (QuotientAddGroup.mk_surjective (x i)).choose,
        funext fun i => (QuotientAddGroup.mk_surjective (x i)).choose_spec⟩
    have h1 := (ContinuousMap.evalCLM ℂ (fun i => (t i : UnitAddCircle))).hasSum hs.hasSum
    simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      w746633] at h1
    simpa using h1.unique (h t)
  funext m
  have h2 := (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure (UnitAddTorus ι)) ℂ).hasSum
    hs.hasSum
  rw [hF, map_zero] at h2
  simp only [map_smul] at h2
  have h2' : HasSum (fun n => c n • mFourierLp (d := ι) 2 n) 0 := h2
  have h3 := (innerSL ℂ (mFourierLp (d := ι) 2 m)).hasSum h2'
  simp only [innerSL_apply_apply, inner_smul_right, map_zero] at h3
  simp only [orthonormal_iff_ite.mp orthonormal_mFourier] at h3
  have h4 : HasSum (fun n => c n * if m = n then (1 : ℂ) else 0) (c m) := by
    have e : (fun n => c n * if m = n then (1 : ℂ) else 0) =
        fun n => if n = m then c m else 0 := by
      funext n
      by_cases hn : n = m
      · simp [hn]
      · simp [hn, Ne.symm hn]
    rw [e]
    exact hasSum_ite_eq m (c m)
  simpa using h4.unique h3

end w439130.w611278
