import P.M33888
import P.M66577

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306.w063834

namespace w675311.w063834

def v804745 (a b : ℕ) (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K]
  (S : Finset (HeightOneSpectrum (𝓞 K))), ∃ T : Finset (Ideal (MvPolynomial (Fin N) K)),
    (T.card : ℝ) ≤ Real.exp (c N d (finrank ℚ K) * v966035 S) ∧
    (∀ J ∈ T, ∃ G : Set (MvPolynomial (Fin N) K), (∀ f, f ∈ J ↔ v795985 (Ideal.span G) f) ∧
      ∀ f ∈ G, f.IsHomogeneous d ∧ ∀ α, Height.logHeight₁ (f.coeff α) ≤ c N d (finrank ℚ K) * v966035 S) ∧
    ∀ I : Ideal (MvPolynomial (Fin N) K), w887255 n d a b I → w958147 I →
      (∀ v ∉ S, w060234 n d a b (v.valuation K).valuationSubring I) → ∃ g : GL (Fin N) K, move g I ∈ T

def v502029 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a, 0 < a → v804745 a 0 fun N d r => (2 * r) ^ G (N + d + a)

def w695740 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ a b, 0 < a → 0 < b → v804745 a b fun N d r => G (N + d + a + b + r)

end w675311.w063834
