module
public import P.M64584

@[expose] public section

namespace w387988.w875162.w683573

theorem w267817 : w562031 := by
  intro f R B k hR hf hB
  have w005232 : DiffContOnCl ℂ f (Metric.ball 0 R) :=
    (hf.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR w005232
    fun z hz => hB z (Metric.sphere_subset_closedBall hz)

end w387988.w875162.w683573
