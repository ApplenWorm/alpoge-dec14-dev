import P.M99756

noncomputable section
namespace w439130.w660845.w517469
open NumberField MvPolynomial Module w845435 IsDedekindDomain

def w093581 (K : Type) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K + (1 + Real.log (finrank ℚ K)) ^ 2 ^ 55

def w092545 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K) (H : ℝ),
  G.totalDegree ≤ δ → w650212 (map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → ∀ j,
    w351061.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 * (H + w093581 K)

def w137641 : Prop := ∀ (δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), G.totalDegree ≤ δ → w830753 (map i G) g n → 2 < 2 * g + n →
    (∀ m, w351061.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 → (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      w351061.ht (P j) ≤ (δ : ℝ) ^ 2 ^ 420 *
        (H + (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ K + w093581 K)

end w439130.w660845.w517469
