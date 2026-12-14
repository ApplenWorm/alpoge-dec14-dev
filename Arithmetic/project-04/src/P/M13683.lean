module
public import P.M24128
public import P.M21423

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Height Module
open scoped nonZeroDivisors

section w738162
variable (L : Type) {K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

def w620455 (R : Set K) (ω : ⋀[K]^g Ω[K⁄L]) : Prop :=
  ∃ (n : ℕ) (a : Fin n → K) (f : Fin n → Fin g → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • exteriorPower.ιMulti K g fun i => KaehlerDifferential.D L K (f j i)

def w605109 (O : Subalgebra (𝓞 L) K) : Prop :=
  (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def w170831 (R : Type) [CommRing R] [Algebra R L] (ω : ⋀[K]^g Ω[K⁄L]) : Set L :=
  {c | ∀ O, w605109 L O → (∀ r : R, algebraMap L K (algebraMap R L r) ∈ O) →
    w620455 L O (algebraMap L K c • ω)}
end w738162

variable {L : Type} [Field L]

structure w611878 (A : w864268 L) (R : Type) [CommRing R] [Algebra R L] where
  left : Scheme.{0}
  hom : left ⟶ Spec (.of R)
  smooth : Smooth hom
  separated : IsSeparated hom
  w004176 : QuasiCompact hom
  w630204 : A.toOver.left ⟶ left
  isPullback : IsPullback w630204 A.toOver.hom hom (Spec.map (CommRingCat.ofHom (algebraMap R L)))

namespace w611878
variable {A : w864268 L} {R : Type} [CommRing R] [Algebra R L] (𝒩 : w611878 A R)

def w119823 : Prop := ∀ (Y Y' : Scheme.{0}) (y : Y ⟶ Spec (.of R)) (y' : Y' ⟶ Spec (.of L)) (j : Y' ⟶ Y),
  Smooth y → IsPullback j y' y (Spec.map (CommRingCat.ofHom (algebraMap R L))) →
    ∀ φ : Y' ⟶ A.toOver.left, φ ≫ A.toOver.hom = y' → ∃! f : Y ⟶ 𝒩.left, f ≫ 𝒩.hom = y ∧ j ≫ f = φ ≫ 𝒩.w630204

def w461946 (z : 𝒩.left) : Set A.v777681 :=
  {x | ∃ (U : 𝒩.left.Opens) (_ : z ∈ U) (_ : Nonempty (𝒩.w630204 ⁻¹ᵁ U)) (s : Γ(𝒩.left, U)),
    x = A.toOver.left.germToFunctionField (𝒩.w630204 ⁻¹ᵁ U) (𝒩.w630204.app U s)}

def w036980 {g : ℕ} (ω : ⋀[A.v777681]^g Ω[A.v777681⁄L]) : Set L :=
  {c | ∀ z, w620455 L (𝒩.w461946 z) (algebraMap L A.v777681 c • ω)}
end w611878

def w106492 (P : ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : w864268 L),
    w611878 A R → Prop) : Prop :=
  ∀ (L R : Type) [Field L] [NumberField L] [CommRing R] [Algebra (𝓞 L) R] [Algebra R L] [IsScalarTower (𝓞 L) R L]
    (S : Submonoid (𝓞 L)) [IsLocalization S R] (A : w864268 L) (𝒩 : w611878 A R), P L R A 𝒩

def w594461 : Prop := w106492 fun L R _ _ _ A 𝒩 => 𝒩.w119823 ∨ IsProper 𝒩.hom →
  ∀ g, finrank A.v777681 Ω[A.v777681⁄L] = g → ∀ ω : ⋀[A.v777681]^g Ω[A.v777681⁄L],
    𝒩.w036980 ω = w170831 L R ω

variable [NumberField L]

def w249072 {K L' : Type} [Field K] [Algebra L K] [Field L'] [NumberField L'] {g : ℕ} (m : w219925 L K g)
    (𝔞 : Set L') (H : ℝ) : Prop := ∃ I : FractionalIdeal (𝓞 L')⁰ L', I ≠ 0 ∧ (I : Set L') = 𝔞 ∧
  -(Real.log (FractionalIdeal.absNorm I) / finrank ℚ L' +
    (∑ s : L →+* ℂ, Real.log (m.w484065 s).toReal / 2) / finrank ℚ L) ≤ H

def v133500 (L K : Type) [Field L] [Field K] [Algebra L K]
    (P : ∀ (L' K' : Type) [Field L'] [NumberField L'] [Field K'] [Algebra L' K'] [Algebra K K'], Prop) : Prop :=
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : L →+* L₁), ∀ (L' K' : Type) [Field L'] [NumberField L']
    [Field K'] [Algebra L' K'] [Algebra K K'] (b : L₁ →+* L'),
    w765773 (b.comp a) (algebraMap L K) (algebraMap L' K') (algebraMap K K') → P L' K'

def w668437 (C : ℕ → ℕ → ℕ → ℕ) (P : ∀ (K : Type) [Field K] [NumberField K] (A : w864268 K),
    w219925 K A.v777681 A.dim → ℝ → Prop) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : w864268 K),
    A.w624199 → ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.w428201 w) →
    ∀ m : w219925 K A.v777681 A.dim, m.v703907 → P K A m (((A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ)) *
      ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) / finrank ℚ K) +
        C A.dim n (finrank ℚ K))

def w239330 (C : ℕ → ℕ → ℕ → ℕ) : Prop := w668437 C fun K _ _ A m H =>
  v133500 K A.v777681 fun L' K' _ _ _ _ _ =>
    w249072 m (w170831 L' (𝓞 L') (m.w876779 L' K')) H

def w094780 (C : ℕ → ℕ → ℕ → ℕ) : Prop := w668437 C fun K _ _ A m H =>
  ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (a : K →+* L₁), ∀ (L' : Type) [Field L'] [NumberField L']
    (b : L₁ →+* L') (A' : w864268 L') [Algebra A.v777681 A'.v777681],
    w765773 (b.comp a) (algebraMap K _) (algebraMap L' _) (algebraMap A.v777681 A'.v777681) →
      ∀ 𝒩 : w611878 A' (𝓞 L'), 𝒩.w119823 ∨ IsProper 𝒩.hom →
        w249072 m (𝒩.w036980 (m.w876779 L' A'.v777681)) H

end w439130.w611278.w681870
