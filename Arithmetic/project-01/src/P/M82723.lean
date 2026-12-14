import P.M93374

namespace v790910

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain w217432
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev w756521 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (w756521 i)

noncomputable def w985940 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (w756521 ψ) (by
    simp only [Over.mk_hom, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

def w300491 (A : w589644 F) (i : F →+* R) : Type := Additive (spec i ⟶ A.X)

open MonObj in
noncomputable instance (A : w589644 F) (i : F →+* R) : AddCommGroup (w300491 A i) :=
  inferInstanceAs (AddCommGroup (Additive (spec i ⟶ A.X)))

def w300491.hom {A : w589644 F} {i : F →+* R} (P : w300491 A i) : spec i ⟶ A.X := Additive.toMul P

noncomputable def w300491.v207258 {A : w589644 F} {i : F →+* R} (P : w300491 A i) : Spec (.of R) ⟶ A.X.left :=
  P.hom.left

theorem w300491.ext {A : w589644 F} {i : F →+* R} {P Q : w300491 A i} (h : P.v207258 = Q.v207258) : P = Q :=
  Over.OverMorphism.ext (f := P.hom) (g := Q.hom) h

noncomputable def w300491.map (A : w589644 F) {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R')
    (h : ψ.comp i = i') : w300491 A i →+ w300491 A i' where
  toFun P := Additive.ofMul (w985940 ψ h ≫ P.hom)
  map_zero' := MonObj.comp_one (w985940 ψ h)
  map_add' P Q := MonObj.comp_mul (w985940 ψ h) P.hom Q.hom

noncomputable def dim (A : w589644 F) : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

end Points

variable {K F : w870640}

abbrev w207321 (A : w589644 K) : Type := w300491 A (algebraMap K w340002)

theorem w815726 (g : v419327 K) : (g.1 : w340002 →+* w340002).comp (algebraMap K w340002) = algebraMap K w340002 :=
  RingHom.ext fun z => g.2 z z.2

noncomputable instance (A : w589644 K) : DistribMulAction (v419327 K) (w207321 A) where
  smul g P := w300491.map A (g.1 : w340002 →+* w340002) (w815726 g) P
  one_smul P := by
    apply w300491.ext
    show w756521 (RingHom.id w340002) ≫ P.v207258 = _
    simp [w756521]
  mul_smul g h P := by
    apply w300491.ext
    show w756521 ((g.1 : w340002 →+* w340002).comp (h.1 : w340002 →+* w340002)) ≫ P.v207258 =
      w756521 (g.1 : w340002 →+* w340002) ≫ w756521 (h.1 : w340002 →+* w340002) ≫ P.v207258
    simp [w756521]
  smul_zero g := map_zero (w300491.map A _ (w815726 g))
  smul_add g := map_add (w300491.map A _ (w815726 g))

abbrev w793557 (K : w870640) := HeightOneSpectrum (𝓞 K)

structure v200799 (w : w793557 K) where
  p : ℕ
  [prime : Fact p.Prime]
  e : w340002 →+* PadicAlgCl p
  above : ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e ((z : K) : w340002)‖ < 1

attribute [instance] v200799.prime

def w385141 (w : w793557 K) (n : ℤ) : Prop := (n : 𝓞 K) ∈ w.asIdeal

noncomputable def v558972 (w : w793557 K) : ℕ := Nat.card (𝓞 K ⧸ w.asIdeal)

def w827422 (w : w793557 K) (g : v419327 K) : Prop := ∃ E : v200799 w, w963085 E.e 1 g.1

variable [NumberField K]
end v790910
