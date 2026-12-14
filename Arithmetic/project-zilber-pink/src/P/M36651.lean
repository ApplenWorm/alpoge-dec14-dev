module
public import P.M40987
public import P.M68977
public import P.M32970

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w547866
open w913560
variable {R : w913560}

theorem w625559 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (R.w513829.mono_left R.hU)

theorem w862845 (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (w625559 (R := R)).const_mul k |>.const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' (((R.w513829.mono_left R.hU).eventually_gt_atTop 0).mono fun i hi => ?_)
  field_simp

end w357961.w075803.w547866
