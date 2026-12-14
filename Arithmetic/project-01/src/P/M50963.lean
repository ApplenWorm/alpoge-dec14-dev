import P.M04178

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306.w063834 w675311.w785506

namespace w675311.w335229

variable {N : ℕ}

def v374654 {A : Type} [CommRing A] (n : ℕ) (I : Ideal (MvPolynomial (Fin N) A)) : Prop :=
  ∀ (k : Type) [Field k] (φ : A →+* k) (x : Fin N → k), x ≠ 0 → (∀ f ∈ I, eval₂ φ x f = 0) →
    ∃ w : Fin (n + 1) → Fin N → k, LinearIndependent k w ∧
      (Submodule.span k (Set.range w) : Set (Fin N → k)) = v466447 I φ x

def w774226 {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, v374654 n ((move g I).comap (map (v.valuation K).valuationSubring.subtype))

def v804745 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * v966035 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ v795985 (Ideal.span G) f) ∧ ∀ f ∈ G,
      f.totalDegree ≤ c N d (finrank ℚ K) ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * v966035 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), w887255 n d a b I → w958147 I → w774226 n S I →
      ∃ g : GL (Fin N) K, move g I ∈ T

def v502029 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → v804745 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def w695740 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → v804745 a b fun N d r => G (N + d + a + b + r)

def w692003 {K : Type} [Field K] (n d : ℕ) (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  w403748.w755449 n I ∧ (∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) ∧
    ∀ (R : Type) [Field R] [Algebra K R] (x : Fin N → R), w199692 I x → GT.w909576 K R

def w206673 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))) (κ : ℕ), κ = G (N + d + finrank ℚ K) →
  (∀ I : Ideal (MvPolynomial (Fin N) K), w692003 n d I → w774226 n S I → ∃ (L R : Type) (_ : Field L)
    (_ : NumberField L) (_ : Algebra K L) (_ : Field R) (_ : Algebra L R) (x : Fin N → R) (t : Fin (n + 1) → R)
    (χ : MvPolynomial (Fin (n + 1)) K), finrank ℚ L ≤ κ ∧ w199692 (I.map (map (algebraMap K L))) x ∧
      IntermediateField.adjoin L (Set.range t) = ⊤ ∧ χ ≠ 0 ∧ aeval t (map (algebraMap K L) χ) = 0 ∧ χ.totalDegree ≤ κ ∧
        ∀ α, Height.logHeight₁ (χ.coeff α) ≤ κ * v966035 S) ∧
  ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)), (T.card : ℝ) ≤ Real.exp (κ * v966035 S) ∧
    ∀ I, w692003 n d I → w774226 n S I → ∃ J ∈ T, v405209 K I J

end w675311.w335229
