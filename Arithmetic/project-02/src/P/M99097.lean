module
public import P.M22139

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial w596018

attribute [local instance] MvPolynomial.gradedAlgebra

abbrev w765699 : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) :=
  homogeneousSubmodule (Fin 2) ℚ

noncomputable abbrev w256029 : Scheme := Proj w765699

theorem w274989 (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ w765699 1 :=
  isHomogeneous_X ℚ i

noncomputable abbrev w702092 (i : Fin 2) : w256029.Opens :=
  Proj.basicOpen w765699 (X i)

noncomputable def w746685 : w256029 ⟶ Spec (CommRingCat.of ℚ) :=
  Proj.toSpecZero w765699 ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ (w765699 0)))

@[instance_reducible]
noncomputable def w278752 [IsIntegral w256029] :
    Algebra ℚ w256029.functionField :=
  RingHom.toAlgebra ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ w746685.appTop ≫
    w256029.presheaf.germ ⊤ (genericPoint w256029) trivial).hom

noncomputable def w097255 [IsIntegral w256029] [Nonempty (w702092 0)] :
    w256029.functionField :=
  w256029.germToFunctionField (w702092 0)
    ((Proj.basicOpenIsoAway w765699 (X 0) (w274989 0) one_pos).hom
      (HomogeneousLocalization.Away.mk w765699 (w274989 0) 1 (X 1) (by
        simpa using w274989 1)))

def w435623 : Prop := IsIntegral w256029

def w032384 : Prop := IsProper w746685

def w340266 : Prop := SmoothOfRelativeDimension 1 w746685

def w190710 : Prop := ∀ i, Nonempty (w702092 i)

def w237401 : Prop := ∀ x : w256029, x ∈ w702092 0 ∨ x ∈ w702092 1

def w035599 : Prop :=
  ∀ [IsIntegral w256029] [Nonempty (w702092 0)], w097255 ≠ 0

def w331009 : Prop :=
  ∀ [IsIntegral w256029] [Nonempty (w702092 0)] (x : w256029),
    (x ∈ w702092 0 ↔ w078076 x w097255) ∧
      (x ∈ w702092 1 ↔ w078076 x w097255⁻¹)

def w833264 : Prop :=
  ∀ [IsIntegral w256029] [Nonempty (w702092 0)] (y : w256029.functionField),
    ((∀ x ∈ w702092 0, w078076 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ w278752 {w097255}) ∧
    ((∀ x ∈ w702092 1, w078076 x y) ↔
      y ∈ @Algebra.adjoin ℚ _ _ _ w278752 {w097255⁻¹})

def w155746 : Prop :=
  ∀ [IsIntegral w256029] [Nonempty (w702092 0)],
    @KaehlerDifferential.D ℚ w256029.functionField _ _ w278752 w097255 ≠ 0

def w112096 : Prop :=
  ∃ (pt : w256029) (iso : w256029.residueField pt ≃+* ℚ), ∀ c : ℚ,
    iso ((w256029.residue pt).hom (w256029.presheaf.germ ⊤ pt trivial
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ w746685.appTop).hom c))) = c

def w136884 : Prop :=
  w435623 → w032384 → w340266 → w190710 → w237401 →
    w035599 → w331009 → w833264 → w155746 →
    w112096 → w150255

end w439130.V.w052580
