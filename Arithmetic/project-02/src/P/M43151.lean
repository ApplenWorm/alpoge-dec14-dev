import P.M56556
import P.M78056

noncomputable section
namespace w439130.w285463
open w705092 CategoryTheory AlgebraicGeometry Module IntermediateField NumberField Polynomial
open scoped LaurentSeries

def w593040 {X : Scheme.{0}} [IsIntegral X] (x : X) (f : X.functionField) : Prop :=
  ∃ a ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk x), algebraMap _ X.functionField a = f

variable {F : Type} [Field F]

def w551256 (C : w285463 F) (T : Set C.X) (O : ValuationSubring F) : Prop := ∃ (𝒳 Z : Scheme.{0})
  (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳) (z : Z ⟶ 𝒳), Smooth t ∧ IsProper t ∧
    IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype)) ∧ IsClosedImmersion z ∧ Etale (z ≫ t) ∧
      i ⁻¹' Set.range z = T

variable (F) in
structure Pair : Type 1 where
  C : w285463 F
  x : C.v294081
  Δ : Finset C.X
  closed : ∀ y ∈ Δ, IsClosed {y}
  off : x.v903378 ∉ Δ

namespace Pair
variable (P : Pair F)

def v838020 : ℕ := ∑ y ∈ P.Δ, P.C.hom.residueDegree y

def w127933 (O : ValuationSubring F) : Prop := P.C.w551256 (insert P.x.v903378 P.Δ) O

def v450328 (j : P.C.field →ₐ[F] F⸨X⸩) (I : Ideal (w801563 j)) : Prop :=
  ∀ f (a : w801563 j), j f = a.1 → (a ∈ I ↔ ∀ y ∈ P.Δ, w593040 y f)

def w990958 (u : P.C.field) (f : F[X]) : Prop := F⟮u⟯ = ⊤ ∧ u ∉ w461946 P.x.v903378 ∧ f.Monic ∧
  ∀ p : F[X], f ∣ p ↔ ∀ y ∈ P.Δ, w593040 y (aeval u p)

end Pair

def w078688 {C : w285463 F} (j : C.field →ₐ[F] F⸨X⸩) (y : C.v294081) (χ : w801563 j →ₐ[F] F) : Prop :=
  ∀ f (a : w801563 j), j f = a.1 → w593040 y.v903378 (f - algebraMap F _ (χ a))

def w405187 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (P : Pair F) j, w877088 P.x j →
  w742906 P.C.w236986 (w801563 j) ∧
    ∃ I, P.v450328 j I ∧ I ≠ ⊥ ∧ I.IsRadical ∧ finrank F (w801563 j ⧸ I) = P.v838020

def w463728 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F) (x : C.v294081) j
  (I : Ideal (w801563 j)), w877088 x j → I ≠ ⊥ → I.IsRadical → ∃ Δ h h', (Pair.mk C x Δ h h').v450328 j I

def v295377 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F) (x : C.v294081) j, w877088 x j →
  ∃ e : {y : C.v294081 // y ≠ x} ≃ (w801563 j →ₐ[F] F), ∀ y χ, w078688 j y.1 χ ↔ χ = e y

def w031686 : Prop := ∀ (F : Type) [Field F] [PerfectField F], (∀ P : Pair F, (P.C.w236986 = 0 ↔ ∃ u f,
  P.w990958 u f) ∧ ∀ u f, P.w990958 u f → f.Separable ∧ f.natDegree = P.v838020) ∧
    ∀ f : F[X], f.Monic → f.Separable → ∃ (P : Pair F) (u : P.C.field), P.w990958 u f

def v180655 : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (w : FinitePlace F)
  (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) → (∀ j I, 0 < P.C.w236986 → w877088 P.x j → P.v450328 j I →
    (P.w127933 O ↔ w486990 P.C.w236986 I w.1)) ∧ ∀ u f, P.w990958 u f → (P.w127933 O ↔ w966096 f w)

def w784077 : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) (x : C.v294081)
  (w : FinitePlace F) (O : ValuationSubring F), (∀ a, a ∈ O ↔ w a ≤ 1) →
    (C.v718286 O ↔ C.w551256 {x.v903378} O) ∧
      ∀ j, 0 < C.w236986 → w877088 x j → (C.v718286 O ↔ w060234 C.w236986 (w801563 j) w.1)

def w494574 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g n : ℕ) (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F)
  (I : Ideal A) (w : FinitePlace F), Function.Injective χ → (∀ a, a ∈ I ↔ ∀ i, χ i a = 0) →
    (w486990 g I w.1 ↔ w188439 g χ w.1)

end w439130.w285463
