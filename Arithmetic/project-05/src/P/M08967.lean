module
public import P.M34241

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField IsDedekindDomain

section Field
variable {F : Type} [Field F] [NumberField F]

def w602507 (g : (𝓞 F)[X]) (x : F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x ∨ v.valuation F (aeval x g) < 1),
    Real.log (Ideal.absNorm v.asIdeal)) / Module.finrank ℚ F

def w366142 (g : (𝓞 F)[X]) : MvPolynomial (Fin 2) (𝓞 F) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

end Field

def w845150 (d n : ℕ) (δ A : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ g : (𝓞 F)[X], g.natDegree = n → (g.map (algebraMap (𝓞 F) F)).Separable → ∀ B : ℝ,
      (∀ i, w439130.v896959.w168457 (g.coeff i) ≤ B) → ∀ x : F, aeval x g ≠ 0 →
        ((n : ℝ) - 1 - δ) * w351061.ht x ≤ w602507 g x + ((n : ℝ) - 1 - δ) * A * (w439130.v896959.w627752 F + B)

def w559879 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), (w366142 g).IsHomogeneous (g.natDegree + 1)

def w840020 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]), 1 ≤ g.natDegree → (g.map (algebraMap (𝓞 F) F)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) (w366142 g))

def w502680 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (B : ℝ), (∀ i, w439130.v896959.w168457 (g.coeff i) ≤ B) →
    ∀ c, w439130.v896959.w168457 ((w366142 g).coeff c) ≤ B

def w952074 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 →
    ((w439130.w000119.w009707 (w366142 g) a b : 𝓞 F) : F) = (b : F) ^ (g.natDegree + 1) * aeval ((a : F) / b) g

def w141758 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (g : (𝓞 F)[X]) (a b : 𝓞 F), b ≠ 0 → aeval ((a : F) / b) g ≠ 0 →
    w439130.w000119.w708932 (g.natDegree + 1) (w366142 g) a b ≤ w602507 g ((a : F) / b)

def w313880 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    (∀ (g : (𝓞 F)[X]) (x : F), 0 ≤ w602507 g x) ∧ 0 ≤ w439130.v896959.w627752 F ∧
      ∀ x : F, ∃ a b : 𝓞 F, b ≠ 0 ∧ x = (a : F) / b

def w769351 : Prop :=
  ∀ (n : ℕ) (δ A : ℝ), 2 ≤ n → δ ≤ 1 → 0 ≤ A → w573000 n δ A →
    ∀ g : ℤ[X], g.natDegree = n → (g.map (Int.castRingHom ℚ)).Separable → ∀ B : ℝ,
      (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ a b : ℤ, IsCoprime a b → b * w387988.w808530 g a b ≠ 0 →
        Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
          (w351061.w856042 (b * w387988.w808530 g a b).natAbs : ℝ)

end w439130.w859866
