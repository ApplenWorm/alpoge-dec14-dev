module
public import P.M01028

public section

namespace w439130.w409989.w451509

open Filter Topology

theorem w157148 : w765974 := by
  intro u M h
  have hc : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    refine ⟨M j, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (h j n (M j) hn le_rfl) hj
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨L, hL, fun j N hN => ?_⟩
  have ht : Tendsto (fun N' => |u N - u N'|) atTop (𝓝 |u N - L|) :=
    (tendsto_const_nhds.sub hL).abs
  exact le_of_tendsto ht (eventually_atTop.2 ⟨M j, fun N' hN' => h j N N' hN hN'⟩)

end w439130.w409989.w451509
