import P.M83699

open scoped BigOperators
noncomputable section
namespace w439130.w906888
open NumberField MvPolynomial Module IsDedekindDomain

def w780992 {R : Type} [CommRing R] (m : ℕ) (z : R) : Prop :=
  ∀ (r : ℕ) (s : Fin r → R), Function.Surjective (fun P : MvPolynomial (Fin r) ℤ => aeval s P) →
    ∃ P : MvPolynomial (Fin r) ℤ, ∀ μ : Fin r →₀ ℕ, μ.degree < m →
      (aeval (fun i => (C (s i) + X i : MvPolynomial (Fin r) R)) P).coeff μ = (C z : MvPolynomial (Fin r) R).coeff μ

def w399445 (m : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  40 * m ^ 3 * ((1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F)

def w569765 (F : Type) [Field F] [NumberField F] : Ideal (𝓞 F) :=
  differentIdeal ℤ (𝓞 F) * (differentIdeal ℤ (𝓞 F)).radical

def w343613 : Prop := ∀ (R : Type) [CommRing R] (m : ℕ), (∀ c : ℤ, w780992 m (c : R)) ∧
  (∀ x y : R, w780992 m x → w780992 m y → w780992 m (x + y) ∧ w780992 m (x - y) ∧ w780992 m (x * y)) ∧
  ∀ (m' : ℕ) (x : R), m' ≤ m → w780992 m x → w780992 m' x

def w437652 : Prop := ∀ (F : Type) [Field F] [NumberField F] (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  δ • KaehlerDifferential.D ℤ (𝓞 F) x = 0

def w225708 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (δ x : 𝓞 F), δ ∈ differentIdeal ℤ (𝓞 F) →
  w780992 m (δ ^ m ^ 3 * x)

def w699321 : Prop := ∀ (R : Type) [CommRing R] (x : R), KaehlerDifferential.D ℤ R x = 0 → w780992 2 x

def w332718 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F),
  (∀ (v : HeightOneSpectrum (𝓞 F)) (e : ℕ), v.asIdeal ^ e ∣ w569765 F → ¬ v.asIdeal ^ (e + 1) ∣ w569765 F →
    ∃ (y : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ (e - 1) ∧ 0 < N ∧ x - y ^ N ∈ v.asIdeal ^ e) →
  KaehlerDifferential.D ℤ (𝓞 F) x = 0

end w439130.w906888
