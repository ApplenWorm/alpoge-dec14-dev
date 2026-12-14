import P.M61363
import P.M68283
import P.M33546
import P.M02222
import P.M16659

open MeasureTheory Metric Set Filter Topology

namespace w439130.w772194

open w438592.w316825 in
private theorem w261537 {n : ℕ} {Ω : Set (v506607 n)} (w976298 : IsOpen Ω)
    {f : v506607 n → ℂ} (hf : DifferentiableOn ℂ f Ω) : AnalyticOnNhd ℂ f Ω := by
  intro y hy
  obtain ⟨R, hR, w271975⟩ := nhds_basis_closedBall.mem_iff.1 (w976298.mem_nhds hy)
  have hd := hf.mono w271975
  exact w669302.w761430 hR hd.continuousOn
    (fun z hz => w636448.w005787 hR hd hz) y (mem_ball_self hR)

open w438592.w316825 in
theorem w164870 : w316825 := by
  intro n Ω w976298
  refine ⟨fun h hh => ⟨w261537 w976298 hh, fun y s hs hsub =>
    w894708.w577798 hs (hh.mono hsub)⟩,
    fun h hb => v929928.w199125 w976298 h hb⟩

end w439130.w772194
