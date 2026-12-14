module
public import P.M69832
public import P.M39175
public import P.M46951
public import P.M25005
public import P.M97727
public import P.M38986

@[expose] public section

noncomputable section

namespace w439130.w611278.w960567

open NumberField IsDedekindDomain Height Module

def w408296 (L : ℕ → ℕ) (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ w484546 g M hM (N g M)

def w413407 (L : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M →
    0 < N g M ∧ 0 < b g M ∧ w484546 g M hM (N g M) ∧
      w070969 g M (b g M) ∧ w073470 g M hM ∧
      w837310 g M hM (δ g M) ∧ w089519 g M hM

def w573305 (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ) (g M d : ℕ) : ℝ :=
  d * (Real.log ((N g M * (δ g M).factorial ^ (4 * g) : ℕ) : ℝ) -
    Real.log ((2 * Real.pi) ^ g * Real.sqrt (b g M)))

def w554724 (L : ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ g : ℕ, 0 < L g ∧ ∀ M : ℕ, ∀ hM : 0 < M, L g ∣ M → ∀ d : ℕ,
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, w137641 τ →
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* ℂ) (y : w935068 g M → K),
      finrank ℚ K = d → w046480 i (w667951 M τ) y →
      (∃ ζ : K, IsPrimitiveRoot ζ (M ^ 2)) → w211016 K i τ M →
      ∀ (F : Type) [Field F] [Algebra K F] (ρ : MvPolynomial (w935068 g M) K →ₐ[K] F),
        w099430 K i τ M F ρ → ∀ m : w219925 K (w508860 hM ρ) g, m.v703907 →
          m.w309385 ≤ ((2 * logHeight y + C g M d : ℝ) : EReal)

def w945773 (D d : ℕ) : ℝ :=
  D * d * (Real.log D + Real.log D.factorial)

def w237034 (C : ℕ → ℕ → ℝ) : Prop :=
  ∀ D d : ℕ, ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L], finrank ℚ K = d → finrank K L ≤ D →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ w : HeightOneSpectrum (𝓞 K), w ∉ S → ((D.factorial : ℕ) : 𝓞 K) ∉ w.asIdeal →
        Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal) →
      Real.log |(discr L : ℝ)| ≤
        finrank K L * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
          C D d

def w217057 (D : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ M : ℕ, 0 < M → 8 ∣ M → ∀ g d : ℕ, 0 < D M g d ∧
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (S : Finset (HeightOneSpectrum (𝓞 K))),
      finrank ℚ K = d → A.dim = g → w137641 Ω → A.w239166 σ Ω →
      (∀ w ∉ S, A.w428201 w) →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
        (j : L →ₐ[K] AlgebraicClosure ℚ) (i : L →+* ℂ) (y : w935068 A.dim M → L),
        IsGalois K L ∧ finrank K L ≤ D M g d ∧ i.comp (algebraMap K L) = σ ∧
        w046480 i (w667951 M Ω) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
        A.w784846 (4 * M ^ 2) j ∧ ∀ w : HeightOneSpectrum (𝓞 K), w ∉ S →
          (((D M g d).factorial : ℕ) : 𝓞 K) ∉ w.asIdeal → Algebra.IsUnramifiedIn (𝓞 L) w.asIdeal

def w800876 (M g d : ℕ) : ℕ :=
  ((4 * M ^ 2) ^ (2 * g)).factorial * (d * (4 * M ^ 2)) + 4 * M ^ 2

def w348852 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n d : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K),
    finrank ℚ K = d → A.dim = g → A.w624199 →
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.w428201 w) →
    ∀ m : w219925 K A.v777681 g, m.v703907 →
      m.w309385 ≤ (((g + 1 / (n + 1 : ℝ)) *
        (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) + C g n d : ℝ) :
          EReal)

def w283176 (M₀ : ℕ → ℕ → ℕ) (w089798 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (w688233 : ℕ → ℕ → ℝ) (g n d : ℕ) : ℕ :=
  ⌈(g + 1 / (n + 1 : ℝ)) * |w688233 (D (8 * M₀ g n) g d) d| +
    ∑ d' ∈ Finset.range (D (8 * M₀ g n) g d * d + 1), (w089798 g n (8 * M₀ g n) d' : ℝ)⌉₊

def w635442 : Prop :=
  ∀ (L R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ) (b : ℕ → ℕ → ℝ), w413407 L N δ b →
    (∀ g, 0 < R g) → (∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → w031275 g M hM) →
      w554724 (fun g => L g * R g) (w573305 N δ b)

def w421999 : Prop := w237034 w945773

def w279537 : Prop := w217057 w800876

def w080012 : Prop :=
  ∀ (M₀ : ℕ → ℕ → ℕ) (w089798 : ℕ → ℕ → ℕ → ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ) (w688233 : ℕ → ℕ → ℝ),
    w087014 M₀ w089798 → w217057 D → w982792 →
      w356554 → w237034 w688233 → w161109 →
        w287970 → w348852 (w283176 M₀ w089798 D w688233)

end w439130.w611278.w960567
