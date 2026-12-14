module
public import P.M97360

@[expose] public section

noncomputable section

namespace w439130.w290523

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height

def w698702 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F) : ℤ :=
  -WithZero.log (v.valuation F x)

def w288323 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ^ (1 / 2 : ℝ) * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (1 / 6 : ℝ) ≤
          C * |((4 * a ^ 3 + 27 * b ^ 2 : ℤ) : ℝ)| ^ (1 + δ)

def w351871 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (G : MvPolynomial (Fin 3) ℤ) (e : ℕ) (C : ℝ), G ≠ 0 ∧
    G.IsWeightedHomogeneous ![2, 3, 4] e ∧ ∀ a b x y : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 →
      y ^ 2 = x ^ 3 + a * x + b → MvPolynomial.eval ![x, y, a] G ≠ 0 →
        |(x : ℝ)| ≤ C * max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2) ^ (5 / 3 + δ)

def w827083 {K : Type} [CommRing K] (a x y : K) (t : Fin 4 → K) : Prop :=
  t 0 + t 1 + t 2 + t 3 = 0 ∧
  t 0 * t 1 + t 0 * t 2 + t 0 * t 3 + t 1 * t 2 + t 1 * t 3 + t 2 * t 3 = -6 * x ∧
  t 0 * t 1 * t 2 + t 0 * t 1 * t 3 + t 0 * t 2 * t 3 + t 1 * t 2 * t 3 = 8 * y ∧
  t 0 * t 1 * t 2 * t 3 = -(4 * a + 3 * x ^ 2)

def w859052 {K : Type} [CommRing K] (t : Fin 4 → K) (σ : Equiv.Perm (Fin 4)) : K :=
  (t (σ 0) - t (σ 1)) * (t (σ 1) - t (σ 2)) * (t (σ 2) - t (σ 3))

def w293615 {K : Type} [CommRing K] (t : Fin 4 → K) : Fin 5 → Fin 2 → K :=
  ![![t 0, 1], ![t 1, 1], ![t 2, 1], ![t 3, 1], ![1, 0]]

end w439130.w290523
