module
public import P.M34241

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

def w023032 (g : ℤ[X]) : MvPolynomial (Fin 2) (𝓞 ℚ) :=
  MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
    MvPolynomial.C ((g.coeff i : ℤ) : 𝓞 ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i)

def w860407 : Prop := ∀ g : ℤ[X], (w023032 g).IsHomogeneous (g.natDegree + 1)

def w954789 : Prop :=
  ∀ g : ℤ[X], 1 ≤ g.natDegree → (g.map (Int.castRingHom ℚ)).Separable →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (w023032 g))

def w188367 : Prop :=
  ∀ (g : ℤ[X]) (B : ℝ), (∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B) → ∀ c, w439130.v896959.w168457 ((w023032 g).coeff c) ≤ B

def w783681 : Prop :=
  ∀ (g : ℤ[X]) (a b : ℤ),
    w439130.w000119.w009707 (w023032 g) (a : 𝓞 ℚ) (b : 𝓞 ℚ) = ((b * w387988.w808530 g a b : ℤ) : 𝓞 ℚ)

def w253928 : Prop :=
  ∀ (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 ℚ)) (a b c : ℤ), IsCoprime a b → c ≠ 0 →
    w439130.w000119.w009707 G (a : 𝓞 ℚ) (b : 𝓞 ℚ) = (c : 𝓞 ℚ) →
      w439130.w000119.w708932 q G (a : 𝓞 ℚ) (b : 𝓞 ℚ) ≤ Real.log (w351061.w856042 c.natAbs)

def w049638 : Prop :=
  ∀ a b : ℤ, IsCoprime a b → b ≠ 0 →
    w351061.ht (((a : 𝓞 ℚ) : ℚ) / ((b : 𝓞 ℚ) : ℚ)) = Real.log (max |(a : ℝ)| |(b : ℝ)|)

def w057223 : Prop := w439130.v896959.w627752 ℚ = 1 ∧ ∀ b : ℤ, b ≠ 0 → (b : 𝓞 ℚ) ≠ 0

end w439130.w859866
