import P.M77482

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306.w063834

namespace w675311.w403748

variable {N : ℕ} {A : Type} [CommRing A]

structure w755449 (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop where
  integral : ∀ (k : Type) [Field k] (φ : A →+* k), ∃ P : Ideal (MvPolynomial (Fin N) k), P.IsPrime ∧
    (∀ f, f ∈ P ↔ v795985 (I.map (map φ)) f) ∧ ∀ f ∈ P, f.IsHomogeneous 1 → f = 0
  smooth : ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = v466447 I φ x

def w856574 (n : ℕ) {K : Type} [Field K] (O : ValuationSubring K) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∃ g : GL (Fin N) K, w755449 n ((move g I).comap (map O.subtype))

def v804745 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * v966035 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ v795985 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * v966035 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), w887255 n d a b I → w958147 I →
      (∀ v ∉ S, w856574 n (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def v502029 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → v804745 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def w695740 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → v804745 a b fun N d r => G (N + d + a + b + r)

end w675311.w403748
