import P.M03082

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w595172

theorem w191997 (A : v166225) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.w640768 ℓ S T) : 0 ≤ A.B.w628717 q S T := by
  have h' : Real.log q * A.B.w640768 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.w640768 ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold w585747.w628717 w585747.v759745
  linarith

end w595172

theorem w957322 (deg : w461137.w230433) (summable : w461137.w497794)
    (w862222 : w461137.w760073) : w919065 := by
  intro A q n S T hS hT
  refine ⟨w595172.w191997 A q (summable A S T hS hT), ?_⟩
  have w795580 := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (w862222 A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold v166225.w389865 w585747.w628717
  linarith [hb, w795580]

end w439130.w906888.v602443
