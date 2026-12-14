import P.M11260

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443
open w357961 NumberField w439130.w906888 w439130.w906888.w682013

namespace w161873

private theorem w843357 (A : v166225) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit) :
    0 ≤ Real.log ℓ * A.B.w640768 ℓ U U' :=
  mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem w377772 (A : v166225) (U U' : A.M.Sub Unit) : 0 ≤ A.B.v759745 U U' :=
  tsum_nonneg fun ℓ => w843357 A ℓ U U'

end w161873

open w161873 in
theorem w572559 (parts : Box.w260562) : w161873 := by
  obtain ⟨w795580, hsum, w418967⟩ := parts
  intro A U U' hU hU'
  have hsup := w795580 A U U' hU hU'
  have hs := A.w142242 (A.w842092 hU hU')
  have hi := A.w142242 (A.w067405 hU hU')
  have w152338 := w377772 A U U'
  refine ⟨⟨fun ℓ => ENNReal.toReal_nonneg, fun s => ?_⟩, by linarith, by linarith, w418967 A U U' hU hU'⟩
  have hle : ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' ≤ A.B.v759745 U U' :=
    (hsum A U U' hU hU').sum_le_tsum s fun ℓ _ => w843357 A ℓ U U'
  have heq : ∑ ℓ ∈ s, A.B.w640768 ℓ U U' * Real.log (ℓ : ℕ) = ∑ ℓ ∈ s, Real.log ℓ * A.B.w640768 ℓ U U' :=
    Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
  rw [heq]
  linarith

end w439130.w906888.v602443
