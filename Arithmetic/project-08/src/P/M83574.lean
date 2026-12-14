import Mathlib

noncomputable section
namespace w439130
open CategoryTheory AlgebraicGeometry Module

def w285463.w334086 (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}

def w285463.v996365 {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom

def w285463.w461946 {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range

def w285463.v124024 {X : Scheme.{0}} [IsIntegral X] (U : X.Opens) : Set X.functionField :=
  {f | ∃ (h : genericPoint X ∈ U) (a : Γ(X, U)), X.presheaf.germ U _ h a = f}

structure w285463 (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  hom : X ⟶ Spec (.of F)
  [smooth : SmoothOfRelativeDimension 1 hom]
  [proper : IsProper hom]
  [integral : GeometricallyIntegral hom]

namespace w285463
attribute [instance] smooth proper integral
variable {F : Type} [Field F] (C : w285463 F)

instance : IsIntegral C.X := GeometricallyIntegral.isIntegral_of_subsingleton C.hom

abbrev field : Type := C.X.functionField

instance : Algebra F C.field := (v996365 C.hom).toAlgebra

def w382262 : Submodule F Ω[C.field⁄F] := ⨅ x : C.X, w334086 F (w461946 x)

def w236986 : ℕ := finrank F C.w382262

def v294081 : Type := {x : Spec (.of F) ⟶ C.X // x ≫ C.hom = 𝟙 _}

def v294081.v903378 {C : w285463 F} (x : C.v294081) : C.X := x.1 (IsLocalRing.closedPoint F)

def v718286 (O : ValuationSubring F) : Prop := ∃ (𝒳 : Scheme.{0}) (t : 𝒳 ⟶ Spec (.of O)) (i : C.X ⟶ 𝒳),
  Smooth t ∧ IsProper t ∧ IsPullback i C.hom t (Spec.map (CommRingCat.ofHom O.subtype))

def v896800 (C' : w285463 F) : Prop := ∃ e : C.X ≅ C'.X, e.hom ≫ C'.hom = C.hom

def w918602 (U : C.X.Opens) : Submodule F C.field := Submodule.span F (v124024 U)

def v372544 (U V : C.X.Opens) : Prop := IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤

abbrev v100749 (U V : C.X.Opens) : Type :=
  C.w918602 (U ⊓ V) ⧸ (C.w918602 U ⊔ C.w918602 V).submoduleOf (C.w918602 (U ⊓ V))

def w384669 : Prop := ∀ (F : Type) [Field F] [PerfectField F] (C : w285463 F), FiniteDimensional F C.w382262 ∧
  (∃ U V, C.v372544 U V) ∧ ∀ U V, C.v372544 U V → FiniteDimensional F (C.v100749 U V) ∧ finrank F (C.v100749 U V) = C.w236986

def v405209 : Prop := ∀ (F : Type) [Field F] (C C' : w285463 F),
  C.v896800 C' ↔ Nonempty (C.field ≃ₐ[F] C'.field)

open NumberField IsDedekindDomain

def w190998 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F), 2 ≤ C.w236986 →
  ENat.card C.v294081 ≤ G (C.w236986 + finrank ℚ F)

def w392824 {F : Type} [Field F] [NumberField F] (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Prop := ∀ l ∉ S, C.v718286 (l.valuation F).valuationSubring

def w894380 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ℕ),
  2 ≤ g → ∃ (n : ℕ) (C : Fin n → w285463 F), ∀ C' : w285463 F, C'.w236986 = g → C'.w392824 S →
    ∃ i, C'.v896800 (C i)

def w710469 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ), 0 < g →
  ∃ (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))), C.w236986 = g ∧ Nonempty C.v294081 ∧ C.w392824 S

end w285463
end w439130
