module
public import P.M40813

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w042521

open CategoryTheory AlgebraicGeometry

variable {L R : Type} [Field L] [CommRing R] [Algebra R L] {A : w864268 L} (𝒩 : w611878 A R)

def w422649 : 𝒩.left := 𝒩.w630204 (genericPoint A.toOver.left)

def w199089 {z : 𝒩.left} (h : w422649 𝒩 ⤳ z) :
    𝒩.left.presheaf.stalk z ⟶ A.toOver.left.functionField :=
  𝒩.left.presheaf.stalkSpecializes h ≫ 𝒩.w630204.stalkMap (genericPoint A.toOver.left)

def w783205 (z : 𝒩.left) : CommRingCat.of R ⟶ 𝒩.left.presheaf.stalk z :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appTop ≫ 𝒩.left.presheaf.germ ⊤ z trivial

abbrev v053626 (z : 𝒩.left) : Algebra R (𝒩.left.presheaf.stalk z) :=
  (w783205 𝒩 z).hom.toAlgebra

def w150976 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : w864268 L) (𝒩 : w611878 A R) (z : 𝒩.left) (h : w422649 𝒩 ⤳ z),
      Function.Injective (w199089 𝒩 h).hom

def w138085 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [IsDomain R] [Algebra R L] [IsFractionRing R L]
    (A : w864268 L) (𝒩 : w611878 A R) (z : 𝒩.left) (h : w422649 𝒩 ⤳ z)
    (x : A.v777681), ∃ a b : 𝒩.left.presheaf.stalk z,
      (w199089 𝒩 h).hom b ≠ 0 ∧ x * (w199089 𝒩 h).hom b = (w199089 𝒩 h).hom a

def w501136 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : w864268 L) (𝒩 : w611878 A R)
    (z : 𝒩.left), letI := v053626 𝒩 z
      Algebra.EssFiniteType R (𝒩.left.presheaf.stalk z) ∧ Algebra.FormallySmooth R (𝒩.left.presheaf.stalk z)

def w044162 : Prop :=
  ∀ (L R : Type) [Field L] [CommRing R] [Algebra R L] (A : w864268 L) (𝒩 : w611878 A R)
    (z : 𝒩.left) (h : w422649 𝒩 ⤳ z) (r : R),
      (w199089 𝒩 h).hom ((w783205 𝒩 z).hom r) = algebraMap L A.v777681 (algebraMap R L r)

end w439130.w611278.w681870.w042521
