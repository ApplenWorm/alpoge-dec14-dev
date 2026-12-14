import P.M95339

namespace w217432

open CategoryTheory AlgebraicGeometry MonObj

structure w589644 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] w589644.grp w589644.proper w589644.integral
section
variable {F Ω : Type} [Field F] [Field Ω]

instance (A : w589644 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

abbrev w589644.w703009 (A : w589644 F) (i : F →+* Ω) : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ A.X

def w492574 {A : w589644 F} {i : F →+* Ω} (ψ : RingAut Ω) (P Q : A.w703009 i) : Prop :=
  Spec.map (CommRingCat.ofHom (ψ : Ω →+* Ω)) ≫ P.left = Q.left

end

noncomputable def v163401 {k M : w870640} (h : k ≤ M) : v419327 M →* v419327 k :=
  Subgroup.inclusion fun _ hg z hz => hg z (h hz)

end w217432
