module
public import P.M26446

@[expose] public section

namespace w387988

open Real UpperHalfPlane

theorem w851647 (H : ℂ → ℂ) (hH : MeromorphicOn H (Metric.ball 0 1))
    (h0 : ∀ᶠ q in nhdsWithin (0 : ℂ) {0}ᶜ, H q = 0) :
    {q : ℂ | ‖q‖ < 1 ∧ H q ≠ 0}.Countable := by
  have hU : IsPreconnected (Metric.ball (0 : ℂ) 1) := (convex_ball 0 1).isPreconnected
  have w362238 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have htop : ∀ y ∈ Metric.ball (0 : ℂ) 1, ∀ᶠ z in nhdsWithin y {y}ᶜ, H z = 0 := fun y hy =>
    meromorphicOrderAt_eq_top_iff.mp (hH.meromorphicOrderAt_eq_top_of_isPreconnected hU w362238 hy
      (meromorphicOrderAt_eq_top_iff.mpr h0))
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  rintro y ⟨hy, -⟩
  have hy' : y ∈ Metric.ball (0 : ℂ) 1 := by simpa using hy
  rw [Filter.inf_principal_eq_bot]
  filter_upwards [htop y hy'] with z hz
  simp [hz]

end w387988
