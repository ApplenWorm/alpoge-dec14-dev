import P.M69152
import P.M85888

open scoped BigOperators
noncomputable section
namespace w439130.w000119
open MvPolynomial NumberField w439130.v896959 w439130.F
open w357961.w560388.w574028 (ex)

def w381272 {R : Type} [CommRing R] (j : R) (G : MvPolynomial (Fin 2) R) : MvPolynomial (Fin 2) R :=
  aeval ![X 0 - C j * X 1, X 1] G

def w316249 (d q r : ℕ) : ℕ := 100 * (q + 1) ^ 3 * (d + q + 2) ^ 2 + 100 * d * (r + 1) ^ 4 + w859182 d

structure w826054 (F : Type) [Field F] [NumberField F] (r : ℕ) where
  num : 𝓞 F
  den : 𝓞 F
  shift : ℕ
  zeta : 𝓞 F
  beta : 𝓞 F
  w379329 : ℤ
  part : Fin (r ^ 2 + 1) → 𝓞 F
  w717333 : ℤ
  w433116 : 𝓞 F
  w073645 : 𝓞 F
  w214677 : 𝓞 F
  w627731 : ℤ
  w139132 : 𝓞 F
  w586642 : Polynomial (𝓞 F)
  w418693 : Polynomial (𝓞 F)

namespace w826054
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

def v489398 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : MvPolynomial (Fin 2) (𝓞 F) := w381272 (R.shift : 𝓞 F) G

def v080867 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := w009707 (R.v489398 G) R.num R.den

def w464261 (R : w826054 F r) : 𝓞 F := ∏ j, R.part j ^ (ex r j - 1)

structure w767388 (R : w826054 F r) (q : ℕ) (G : MvPolynomial (Fin 2) (𝓞 F)) (a b : 𝓞 F) (B : ℝ) : Prop where
  w001141 : ((R.num : 𝓞 F) - R.shift * R.den) * b = R.den * a
  w305471 : R.zeta * R.beta = R.w379329
  split : (R.w717333 : 𝓞 F) * R.v080867 G = (∏ j, R.part j ^ ex r j) * R.w433116
  w096180 : R.w073645 * R.num + R.w214677 * R.den = R.w627731
  w739387 : R.w586642 * w193011 (R.v489398 G) + R.w418693 * Polynomial.derivative (w193011 (R.v489398 G)) =
    Polynomial.C R.w139132
  w330723 : R.den ≠ 0
  w582849 : R.v080867 G ≠ 0
  w257744 : R.w379329 ≠ 0 ∧ R.w717333 ≠ 0 ∧ R.w627731 ≠ 0 ∧ R.w139132 ≠ 0
  w037721 : w009707 (R.v489398 G) 0 1 ≠ 0
  w475112 : (R.v489398 G).IsHomogeneous q
  coeff : ∀ i, w168457 ((R.v489398 G).coeff i) ≤
    B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1)
  w224695 : w168457 R.w139132 ≤
    8 * q ^ 2 * (B + q * Real.log (2 * (Module.finrank ℚ F + q + 1)) + Real.log (q + 1) + 1)
  w390754 : ∀ w : InfinitePlace F, w351061.ht ((a : F) / b) - Module.finrank ℚ F * w627752 F -
    Real.log (2 * (Module.finrank ℚ F + q + 1)) ≤ Real.log (w (R.num : F))
  w391816 : w168457 R.num ≤ w351061.ht ((a : F) / b) + w627752 F + Real.log (Module.finrank ℚ F + q + 1)
  w269857 : w168457 R.den ≤ w351061.ht ((a : F) / b) + w627752 F
  w720017 : Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) ≤ Module.finrank ℚ F * w627752 F
  w812382 : Real.log |(R.w379329 : ℝ)| ≤ Module.finrank ℚ F * w627752 F
  w241354 : w168457 (R.v080867 G * R.zeta ^ r) ≤ w370835 (R.v080867 G) / Module.finrank ℚ F + r * w627752 F
  w663912 : w168457 R.beta ≤ (w168457 (R.v080867 G) - w370835 (R.v080867 G) / Module.finrank ℚ F) / r + Module.finrank ℚ F * w627752 F
  w517859 : Real.log |(R.w717333 : ℝ)| ≤ (r : ℝ) ^ 4 * Module.finrank ℚ F * w627752 F
  w893332 : ∀ k : Fin (r ^ 2 + 1) → ℕ, (∀ j, k j ≤ ex r j) →
    w168457 (∏ j, R.part j ^ k j) ≤ w168457 (R.v080867 G) + (r : ℝ) ^ 4 * w627752 F
  w935371 : (1 - 2 / (r : ℝ)) * w370835 (R.v080867 G) - w538677 (Ideal.span {R.v080867 G}) ≤ w370835 R.w464261
  radical : w538677 (Ideal.span {R.v080867 G}) ≤
    Module.finrank ℚ F * w708932 q G a b + Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ)
  w115058 : Real.log |(R.w627731 : ℝ)| ≤
    Real.log (Ideal.absNorm (Ideal.span {R.num, R.den}) : ℝ) + w859182 (Module.finrank ℚ F) * w627752 F
  w579351 : w168457 R.w073645 ≤ Module.finrank ℚ F * w168457 R.den + w859182 (Module.finrank ℚ F) * w627752 F

def w223371 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) (K' : ℕ) : w667447 r → 𝓞 F :=
  Sum.elim ![R.num, R.den, R.beta, R.v080867 G * R.zeta ^ r, R.zeta, R.w433116, R.num ^ K' * R.w464261, R.w073645,
    R.w214677] R.part

def v565426 (R : w826054 F r) (G : MvPolynomial (Fin 2) (𝓞 F)) : 𝓞 F := w009707 (R.v489398 G) 0 1 * R.w139132

end w826054

end w439130.w000119
