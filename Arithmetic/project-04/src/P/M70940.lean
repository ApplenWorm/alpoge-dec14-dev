import P.M93602
import P.M43443
import P.M28527
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w985791.w524132
open w901613 MvPolynomial Module w955610
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem w205434 (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, w527511 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* w418758 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, w488775 O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → w488775 O N (T g) 1) ∧
        1 ≤ O.valuation (w561243 fun a => T (x a / x c)).det ^ j * O.valuation (w527511 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  w441089.w205434 hy hD S₀ hS N j hj x hx

end
end w985791.w524132
