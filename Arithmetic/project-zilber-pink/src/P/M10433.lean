import Mathlib
import P.M08264

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

variable {N : ℕ} [NeZero N] {K : Type*} [Field K] [NumberField K] [IsCyclotomicExtension {N} ℚ K]

theorem w853774 (v : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime)
    (w237598 : ¬ p ∣ N) (w573381 : (p : 𝓞 K) ∈ v.asIdeal) :
    Ideal.absNorm v.asIdeal = p ^ orderOf (p : ZMod N) := by
  have : Fact p.Prime := ⟨hp⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have : v.asIdeal.LiesOver (Ideal.span {((p : ℕ) : ℤ)}) :=
    (Ideal.liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr
      (by simpa using w573381)
  rw [← Ideal.pow_inertiaDeg p v.asIdeal,
    IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p K v.asIdeal w237598]

end w052580

end v648205
