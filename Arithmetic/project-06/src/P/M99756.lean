import P.M10993
import P.M61616

noncomputable section
namespace w439130.w660845
open NumberField MvPolynomial IntermediateField Module w845435 IsDedekindDomain

def w830753 (G : MvPolynomial (Fin 2) w340002) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w340002 Ω) (x y : Ω),
    Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ w541206 Ω g ∧
      {v : w877358 Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n

def w137641 : Prop := ∀ (d δ g n : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (S : Finset (HeightOneSpectrum (𝓞 K))), finrank ℚ K = d → G.totalDegree ≤ δ → w830753 (map i G) g n →
    2 < 2 * g + n → (∀ m, w351061.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K, eval P G = 0 →
    (∀ v ∉ S, ∀ j, v.valuation K (P j) ≤ 1) → ∀ j,
      w351061.ht (P j) ≤ (15 * δ * d : ℝ) ^ (2 * 10 ^ 9 * d) *
          (1 + H + Real.log |(discr K : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal)) +
        (15 * δ * d : ℝ) ^ (4 * 10 ^ 16 * d)

def w275517 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), v686540 f δ H →
  w830753 (map (Int.castRingHom w340002) f) g n → 0 < g → ∀ z : Fin 2 → ℤ, eval z f = 0 → ∀ j, |z j| ≤ 2 ^ v436608 δ H

end w439130.w660845
