module
public import P.M99097

@[expose] public section

namespace w439130.V.w052580

open AlgebraicGeometry CategoryTheory MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def w370002 :
    HomogeneousLocalization.Away w765699 (X 0 : MvPolynomial (Fin 2) ℚ) →+* ℚ :=
  (IsLocalization.Away.lift (X 0 : MvPolynomial (Fin 2) ℚ)
      (g := MvPolynomial.eval (Pi.single 0 1)) (by simp)).comp
    (algebraMap _ (Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)))

private noncomputable def w298263 : Spec (CommRingCat.of ℚ) ⟶ w256029 :=
  Spec.map (CommRingCat.ofHom w370002) ≫
    Proj.awayι w765699 (X 0) (w274989 0) one_pos

theorem w193124 : w112096 := by
  set p := Scheme.SpecToEquivOfField ℚ w256029 w298263
  let s : ℚ →+* w256029.residueField p.1 :=
    (w256029.residue p.1).hom.comp ((w256029.presheaf.germ ⊤ p.1 trivial).hom.comp
      ((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ w746685.appTop).hom)
  have hs : ∀ c, p.2.hom (s c) = c := fun c => by
    rw [← RingHom.comp_apply, Subsingleton.elim (p.2.hom.comp s) (RingHom.id ℚ)]
    rfl
  exact ⟨p.1, RingEquiv.ofBijective p.2.hom ⟨p.2.hom.injective, fun c => ⟨s c, hs c⟩⟩, hs⟩

end w439130.V.w052580
