import P.M27980
import P.M44989
import P.M86432
import P.M78307

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.E.v307400
open w357961 w357961.v746865 w903466

theorem w191997 {A : v746865} (d : v622112 A) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (hS : A.v968609 S)
    (hT : A.v968609 T) : 0 ≤ w628717 A q S T := by
  have h : Real.log q * A.w640768 q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.w640768 ℓ S T := by
    have h' := (w927660.w249673 d hS hT).sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rw [Finset.sum_singleton] at h'
    exact h'
  unfold w628717 w175802.w332695
  linarith

theorem w843086 : w276988 := by
  intro A d q n S T hS hT
  refine ⟨w191997 d q hS hT, ?_⟩
  have w795580 := d.v281426 hS hT
  have hb := v746865.w746029 q d hS hT n
  have w463900 : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hb' := mul_le_mul_of_nonneg_left hb w463900
  simp only [Fintype.card_unit, Nat.cast_one] at w795580
  unfold w389865 w628717 w175802.w332695
  linarith [hb', w795580]

end w439130.E.v307400
