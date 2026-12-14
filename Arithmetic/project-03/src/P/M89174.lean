module
public import P.M61307

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w217716.w039529
open NumberField IsDedekindDomain

def w365929 : Prop :=
  ∀ (L K : Type) [Field L] [Infinite L] [Field K] [Algebra L K] (n : ℕ) (ι : Type) [Fintype ι]
    (r : ι → K), IntermediateField.adjoin L (Set.range r) = ⊤ →
    (∃ x : Fin n → K, IsTranscendenceBasis L x) →
    ∃ a : Fin n → ι → L, AlgebraicIndependent L (fun j => ∑ c, algebraMap L K (a j c) * r c) ∧
      ∀ c, IsIntegral (Algebra.adjoin L (Set.range fun j => ∑ c, algebraMap L K (a j c) * r c)) (r c)

def w069399 : Prop :=
  ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n : ℕ) (u : Fin n → K),
    AlgebraicIndependent L u → FiniteDimensional (IntermediateField.adjoin L (Set.range u)) K →
    ∃ (θ : K) (f A B : Polynomial (MvPolynomial (Fin n) L)) (D : MvPolynomial (Fin n) L),
      IntermediateField.adjoin L (Set.range u ∪ {θ}) = ⊤ ∧ f.Monic ∧
      f.eval₂ (MvPolynomial.aeval u).toRingHom θ = 0 ∧
      A * f + B * Polynomial.derivative f = Polynomial.C D ∧ D ≠ 0

def w060234 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (n : ℕ) (u : Fin n → K) (θ : K)
    (f A B : Polynomial (MvPolynomial (Fin n) L)) (D : MvPolynomial (Fin n) L)
    (ι κ : Type) [Fintype ι] [Fintype κ] (s : ι → K) (e : κ → L),
    IsTranscendenceBasis L u → (∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) →
    IntermediateField.adjoin L (Set.range u ∪ {θ}) = ⊤ →
    f.eval₂ (MvPolynomial.aeval u).toRingHom θ = 0 → D ≠ 0 →
    (∀ i, IsIntegral (Algebra.adjoin L (Set.range u)) (s i)) →
    ∃ S : Finset (HeightOneSpectrum (𝓞 L)), ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K']
      [Algebra L' K'] (j : L →+* L') (φ : K →+* K'),
      w765773 j (algebraMap L K) (algebraMap L' K') φ →
      ∀ w' : HeightOneSpectrum (𝓞 L'), (∀ w ∈ S, ¬@w886516 L L' _ _ _ _ j.toAlgebra w w') →
        AlgebraicIndependent L' (φ ∘ u) ∧
        IntermediateField.adjoin L' (Set.range (φ ∘ u) ∪ {φ θ}) = ⊤ ∧
        (f.map (MvPolynomial.map j)).eval₂ (MvPolynomial.aeval (φ ∘ u)).toRingHom (φ θ) = 0 ∧
        (∀ i d, w'.valuation L' (j ((f.coeff i).coeff d)) ≤ 1) ∧
        (∀ i d, w'.valuation L' (j ((B.coeff i).coeff d)) ≤ 1) ∧
        (∀ d, w'.valuation L' (j (D.coeff d)) ≤ 1) ∧ (∃ d, w'.valuation L' (j (D.coeff d)) = 1) ∧
        (∀ k, w'.valuation L' (j (e k)) ≤ 1) ∧
        ∀ O : ValuationSubring K', w481207 w' (φ ∘ u) O → ∀ i, φ (s i) ∈ O

def w406793 : Prop :=
  ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (n : ℕ) (u : Fin n → K) (θ : K)
    (w : HeightOneSpectrum (𝓞 L)) (f A B : Polynomial (MvPolynomial (Fin n) L))
    (D : MvPolynomial (Fin n) L) (O : ValuationSubring K),
    IntermediateField.adjoin L (Set.range u ∪ {θ}) = ⊤ → f.Monic →
    f.eval₂ (MvPolynomial.aeval u).toRingHom θ = 0 →
    A * f + B * Polynomial.derivative f = Polynomial.C D →
    (∀ i d, w.valuation L ((f.coeff i).coeff d) ≤ 1) →
    (∀ i d, w.valuation L ((B.coeff i).coeff d) ≤ 1) →
    (∀ d, w.valuation L (D.coeff d) ≤ 1) → (∃ d, w.valuation L (D.coeff d) = 1) →
    w481207 w u O → (∀ c : L, algebraMap L K c ∈ O ↔ w.valuation L c ≤ 1) →
    (∀ q : L, q ≠ 0 → w.valuation L q < 1 →
      (∀ x : K, ∃ k : ℕ, algebraMap L K (q ^ k) * x ∈ O) ∧
        ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L K q)⁻¹ ∈ O) →
    (∀ x : K, ∃ c : L, O.valuation x = O.valuation (algebraMap L K c)) ∧
      ∀ x ∈ O, ∃ q : Polynomial K,
        (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ IntermediateField.adjoin L (Set.range u)) ∧
        O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1

end w439130.w611278.w681870.w217716.w039529
