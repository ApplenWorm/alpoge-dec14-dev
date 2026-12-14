module
public import P.M21423
public import P.M63948
public import P.M27534

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain Module Matrix AlgebraicGeometry Height

def w235342 (K : Type) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K

def w254151 {F : Type} [Field F] {A : w864268 F} {σ : F →+* ℂ} {G : ℕ}
    (u : (Fin A.dim → ℂ) →+ A.v566686 σ) (τ : Matrix (Fin G) (Fin G) ℂ)
    (N : Matrix (Fin G) (Fin A.dim) ℂ) (R : Matrix (Fin A.dim) (Fin G) ℂ) : Prop :=
  (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
    (∀ m : Fin G ⊕ Fin G → ℤ, u (R *ᵥ fromCols τ 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
    ∀ v, u v = 0 ↔ ∃ m : Fin G ⊕ Fin G → ℤ, N *ᵥ v = fromCols τ 1 *ᵥ fun j => (m j : ℂ)

def w384642 {K : IntermediateField ℚ (AlgebraicClosure ℚ)} (w : HeightOneSpectrum (𝓞 K))
    (L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) →
    w864268.w432164 w γ → ∀ x ∈ L, γ x = x

def w861949 (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) : Prop :=
  ∀ γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ, (∀ x : K, γ x = x) → ∀ x ∈ L, γ x ∈ L

def w276027 : Prop :=
  ∀ (g : ℕ) (ε : ℝ), 0 < ε → ∃ M₀ : ℕ, 0 < M₀ ∧ 8 ∣ M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ d : ℕ,
    ∃ (D : ℕ) (C : ℝ), ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : w864268 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.v566686 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.w428201 w) → w864268.w420814 t u →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : w935068 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        w137641 τ ∧ w046480 i (w667951 M τ) y ∧ finrank ℚ L ≤ D ∧
          w254151 u τ N R ∧
          2 * logHeight y / finrank ℚ L ≤ (8 * g + ε) * w235342 K S + C

def w179351 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ d : ℕ, ∃ D : ℕ,
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
      (X : w864268 K) (S : Finset (HeightOneSpectrum (𝓞 K))) (σ : K →+* ℂ)
      (U : X.toOver.left.Opens) (t : Fin X.dim → Γ(X.toOver.left, U))
      (u : (Fin X.dim → ℂ) →+ X.v566686 σ),
      finrank ℚ K ≤ d → X.dim = g → (∀ w ∉ S, X.w428201 w) → w864268.w420814 t u →
      ∃ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) (_ : NumberField L) (i : L →+* ℂ)
        (τ : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ) (y : w935068 (8 * g) M → L)
        (N : Matrix (Fin (8 * g)) (Fin X.dim) ℂ) (R : Matrix (Fin X.dim) (Fin (8 * g)) ℂ),
        K ≤ L ∧ w137641 τ ∧ w046480 i (w667951 M τ) y ∧ finrank ℚ L ≤ D ∧
          w254151 u τ N R ∧
          ∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → w384642 w L

def w633139 : Prop :=
  ∀ D d : ℕ, ∃ C : ℝ, ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K]
    [NumberField L], K ≤ L → finrank ℚ K ≤ d → finrank ℚ L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w ∉ S, ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → w384642 w L) →
      Real.log |(discr L : ℝ)| / finrank ℚ L ≤ w235342 K S + C

def w832918 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L], K ≤ L →
    ∃ L' : IntermediateField ℚ (AlgebraicClosure ℚ), L ≤ L' ∧ FiniteDimensional ℚ L' ∧
      finrank ℚ L' ≤ (finrank ℚ L).factorial ∧ w861949 K L' ∧
      ∀ w : HeightOneSpectrum (𝓞 K), w384642 w L → w384642 w L'

def w887094 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ L] (h : K ≤ L),
    w861949 K L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      IsGalois K L

def w458889 : Prop :=
  ∀ (K L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] [NumberField L] (h : K ≤ L),
    w861949 K L → ∀ w : HeightOneSpectrum (𝓞 K), w384642 w L →
      letI : Algebra K L := (IntermediateField.inclusion h).toRingHom.toAlgebra
      Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def w932106 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), n ≠ 0 →
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), (∀ w : HeightOneSpectrum (𝓞 K), (n : 𝓞 K) ∈ w.asIdeal → w ∈ T) ∧
      ∑ w ∈ T, Real.log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ K * Real.log n

def w316339 : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    Real.log |(discr F : ℝ)| / finrank ℚ F ≤ Real.log |(discr L : ℝ)| / finrank ℚ L

end w439130.w611278
