import Mathlib

namespace w807688

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Height
open scoped Polynomial nonZeroDivisors ComplexConjugate

section Galois
variable {Ω : Type} [Field Ω]

def v050344 (S : Set Ω) : Subgroup (RingAut Ω) where
  carrier := {g | ∀ z ∈ S, g z = z}
  one_mem' _ _ := rfl
  mul_mem' {a b} ha hb z hz := by
    show a (b z) = z
    rw [hb z hz, ha z hz]
  inv_mem' {a} ha z hz := by
    show a.symm z = z
    rw [RingEquiv.symm_apply_eq, ha z hz]

abbrev w340002 := AlgebraicClosure ℚ

abbrev w870640 := IntermediateField ℚ w340002

noncomputable abbrev v419327 (k : w870640) := v050344 (k : Set w340002)

def w963085 {p : ℕ} [Fact p.Prime] (e : w340002 →+* PadicAlgCl p) (q : ℕ) (g : RingAut w340002) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (g z - z ^ q)‖ < 1

end Galois

structure w589644 (F : Type) [Field F] where
  X : Over (Spec (.of F))
  grp : GrpObj X
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

attribute [instance] w589644.grp w589644.proper w589644.integral

section w062003
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

noncomputable abbrev w756521 (i : F →+* R) : Spec (.of R) ⟶ Spec (.of F) :=
  Spec.map (CommRingCat.ofHom i)

noncomputable abbrev spec (i : F →+* R) : Over (Spec (.of F)) := Over.mk (w756521 i)

noncomputable def w985940 {i : F →+* R} {i' : F →+* R'} (ψ : R →+* R') (h : ψ.comp i = i') :
    spec i' ⟶ spec i :=
  Over.homMk (w756521 ψ) (by
    simp only [Over.mk_hom, w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h])

end w062003

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

instance (A : w589644 F) : IsCommMonObj A.X := isCommMonObj_of_isProper_of_geometricallyIntegral A.X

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

variable {K : w870640}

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

def w827422 (w : w793557 K) (g : v419327 K) : Prop := ∃ E : v200799 w, w963085 E.e 1 g.1

def w685445 (A : w589644 K) (w : w793557 K) (g : v419327 K) : Prop :=
  ∀ (n : ℕ) (P : w207321 A), ¬ w385141 w n → n • P = 0 → g • P = P

def w966096 (A : w589644 K) (w : w793557 K) : Prop := ∀ g, w827422 w g → w685445 A w g

open Classical in
noncomputable def ev {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens)
    (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

structure w236420 {F : w870640} {X : w589644 F} {σ : F →+* ℂ} {I : Type} [Fintype I] {U : X.X.left.Opens}
    (t : I → Γ(X.X.left, U)) (u : (I → ℂ) →+ w300491 X σ) : Prop where
  surj : Function.Surjective u
  w499379 : ∀ (V : X.X.left.Opens) (s : Γ(X.X.left, V)), IsOpen {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V} ∧
    DifferentiableOn ℂ (fun z => ev (u z).v207258 V s) {z | ⊤ ≤ (u z).v207258 ⁻¹ᵁ V}
  mem : ⊤ ≤ (u 0).v207258 ⁻¹ᵁ U
  deriv : HasFDerivAt (fun z i => ev (u z).v207258 U (t i)) (ContinuousLinearMap.id ℂ (I → ℂ)) 0

end w807688
