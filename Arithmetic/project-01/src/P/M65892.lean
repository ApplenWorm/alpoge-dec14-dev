import P.M92620

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w961244
open w357961 NumberField w439130.w906888 w439130.w906888.w682013 w439130.w906888.v602443

theorem w163002 (h : w497794) : w858607 := by
  intro A q U U' s hU hU' hq
  have hsum := (h A U U' hU hU').2
  have hle : ∑ ℓ ∈ insert q s, Real.log ℓ * A.B.w640768 ℓ U U' ≤
      ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.w640768 ℓ U U' :=
    hsum.sum_le_tsum _ fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  rw [Finset.sum_insert hq] at hle
  unfold w585747.w628717 w585747.v759745
  linarith

end w439130.w906888.v602443.w961244
