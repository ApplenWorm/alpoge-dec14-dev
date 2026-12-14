module
public import P.M71087

@[expose] public section

noncomputable section

namespace w387988

open NumberField IsDedekindDomain Real Module Polynomial w351061

def w372658 {F : Type} [Field F] [NumberField F] (f : ℚ[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x f) < 1),
    log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

def w958199 (F : Type) [Field F] [NumberField F] (f : ℚ[X]) (ε C : ℝ) : Prop :=
  ∀ x : F, aeval x f ≠ 0 → ((f.natDegree : ℝ) - 1 - ε) * ht x ≤ w372658 f x + C

def v084879 (f : ℚ[X]) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → w958199 F f ε (err (log |(discr F : ℝ)|))

def w194214 : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, v084879 f d ε (fun L => A * (1 + L))

def w814531 : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ C : ℝ, v084879 f d ε (fun L => L / d + C)

def w607939 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ x : F, x ≠ 0 → x ≠ 1 → ht x ≤ (1 + ε) * w647290 x + C

def w368095 (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ f : ℚ[X], f.Separable → ∀ ε > (0 : ℝ), ∃ C : ℝ, w958199 F f ε C

def w808530 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)

def w043987 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * w808530 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (w856042 (b * w808530 f a b).natAbs : ℝ)

end w387988
