import P.M91970
import P.M75128
set_option autoImplicit false

open Metric Filter Topology w439130.w772194

namespace w675311

theorem w914077 : w705132 → w418408 → w470576 → w568716 := fun z _ T p => by
  refine ⟨_, fun v w₀ r K B Δ w575353 hK w024994 w573381 => w592674.v537254 w575353 hK w024994 w573381 fun G w400965 hG u hu => ?_⟩
  have c : ∀ y ∈ ball w₀ r, ContinuousAt (fun y => Real.log (G y)) y := fun y hy => (hG y hy).1.log (w400965 y).ne'
  have wt : w668776 (ball w₀ r) fun y => Real.log (G y) :=
    ⟨ContinuousOn.upperSemicontinuousOn fun y hy => (c y hy).continuousWithinAt, fun y hy =>
      ⟨Real.log (G y) - 1, (c y hy).eventually (le_mem_nhds (sub_one_lt _))⟩⟩
  refine ((z.w951385 p _ _ isOpen_ball wt).1 fun y hy ψ hψ w382937 v => ?_).2 w₀ u
    fun ζ hζ => w592674.w493449 w₀ (mem_closedBall_zero_iff.1 hζ) hu
  refine T p _ ψ y v 0 (hψ.contDiffAt.of_le (WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))) w382937 ?_
  simp only [Real.exp_log (w400965 _)]
  exact (hG y hy).2 v

end w675311
