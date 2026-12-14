import P.M78056

noncomputable section
namespace w439130.w285463
open w705092 Module NumberField IsDedekindDomain
open scoped LaurentSeries

def w685212 (g r : ℕ) (a b B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] (C : w285463 F) (x : C.v294081) (j : C.field →ₐ[F] F⸨X⸩) (S : Finset (HeightOneSpectrum (𝓞 F))),
  finrank ℚ F ≤ r → C.w236986 = g → w877088 x j → C.w392824 S → ∀ m : ℕ, 0 < m →
    w630947 m (v973109 (w801563 j) E) (m * finrank F E *
      (a * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + b * Real.log |(discr F : ℝ)| + B))

def w564828 : Prop := (∀ n : ℕ, 0 < n → ∀ a < (1 : ℝ), ∀ b B, ¬ w685212 (2 * n + 1 - n.gcd 4) 1 a b B) ∧
  ∀ g r : ℕ, 2 ≤ g → 2 ≤ r → ∀ b < (1 : ℝ), ∀ a B, ¬ w685212 g r a b B

end w439130.w285463
