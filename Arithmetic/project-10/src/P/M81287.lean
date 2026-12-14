module
public import P.M62182

@[expose] public section

namespace w387988

open w351061 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem w760609 {U B : Set ℂ} (hU : IsOpen U)
    (w713276 : U.Nonempty) (hB : B.Countable) (w005232 : closure U ⊆ B ∪ U) : Bᶜ ⊆ U := by
  have hconn : IsPreconnected Bᶜ :=
    (hB.isConnected_compl_of_one_lt_rank (by simp [Complex.rank_real_complex])).isPreconnected
  have w562577 : (Bᶜ ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB.dense_compl ℝ).inter_open_nonempty U hU w713276
    exact ⟨x, hx.2, hx.1⟩
  refine hconn.subset_of_closure_inter_subset hU w562577 ?_
  rintro x ⟨hxU, hxB⟩
  rcases w005232 hxU with h | h
  · exact absurd h hxB
  · exact h

end w387988
