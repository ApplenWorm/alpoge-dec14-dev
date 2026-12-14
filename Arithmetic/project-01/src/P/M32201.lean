module
public import P.M24128
public import P.M21423
public import P.M92227

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open NumberField IsDedekindDomain Module
open scoped Nat

def w133438 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (w : HeightOneSpectrum (𝓞 L)) (N : ℕ), 0 < N → (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
  ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K')
    (_ : Algebra L L') (w' : HeightOneSpectrum (𝓞 L')) (π : L) (t : L'),
    w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ w886516 w w' ∧
    π ≠ 0 ∧ w.valuation L π < 1 ∧ (∀ c : L, w.valuation L c < 1 → w.valuation L c ≤ w.valuation L π) ∧
    t ^ N = algebraMap L L' π ∧ IntermediateField.adjoin K {algebraMap L' K' t} = ⊤

def w535643 : Prop := ∀ (L K L' K' : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'] [Algebra L L'] (g δ l : ℕ)
  (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 L')) (u : Fin g → K) (π : L) (t : L')
  (O : ValuationSubring K'), l.Prime → (l : 𝓞 L) ∈ w.asIdeal → δ < l →
  FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
  w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') → w886516 w w' →
  π ≠ 0 → w.valuation L π < 1 → (∀ c : L, w.valuation L c < 1 → w.valuation L c ≤ w.valuation L π) →
  t ^ δ ! = algebraMap L L' π → IntermediateField.adjoin K {algebraMap L' K' t} = ⊤ →
  w481207 w' (algebraMap K K' ∘ u) O → (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) →
  (∀ q : L', q ≠ 0 → w'.valuation L' q < 1 → (∀ x : K', ∃ k : ℕ, algebraMap L' K' (q ^ k) * x ∈ O) ∧
    ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O) →
  ∀ x : K', ∃ c : L', O.valuation x = O.valuation (algebraMap L' K' c)

def w827135 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (F : IntermediateField k K)
  (O : ValuationSubring K) (δ l : ℕ), l.Prime → δ < l → O.valuation (l : K) < 1 → FiniteDimensional F K →
  finrank F K ≤ δ → ∀ x ∈ O, ∃ q : Polynomial K, (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
    O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1

def w120827 : Prop := ∀ (L K L' K' : Type) [Field L] [Field K] [Algebra L K] [Field L'] [Field K']
  [Algebra L' K'] [Algebra K K'] [Algebra L L'] (g δ : ℕ) (u : Fin g → K),
  w765773 (algebraMap L L') (algebraMap L K) (algebraMap L' K') (algebraMap K K') →
  AlgebraicIndependent L u → FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
  finrank (IntermediateField.adjoin L (Set.range u)) K ≤ δ →
  AlgebraicIndependent L' (algebraMap K K' ∘ u) ∧
    FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' ∧
    finrank (IntermediateField.adjoin L' (Set.range (algebraMap K K' ∘ u))) K' ≤ δ

end w439130.w611278.w681870.w247410
