import P.M91906

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.v795747.w403019

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w634510 (Y : v827334 k K) {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X) : Prop :=
  (∀ b, IsOpenImmersion (ι b) ∧ ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.w667821 b))) ∧
    Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η) ∧
  (∀ x : X, ∃ b q, (ι b).base q = x) ∧
  ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
    (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal

theorem w773653 {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} : w720823 Y f η ↔ ∃ ι, w634510 Y f η ι := Iff.rfl

variable (K) in
abbrev w797221 : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K

def w029298 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ x : X, η.base (w797221 K) ⤳ x

theorem w350494 {A : Subalgebra k K} (q : PrimeSpectrum A) (s : q.asIdeal.primeCompl) :
    IsUnit (A.val.toRingHom s) := by
  refine isUnit_iff_ne_zero.mpr fun h => s.2 ?_
  have : (s : A) = 0 := Subtype.ext h
  rw [this]
  exact q.asIdeal.zero_mem

def w087923 (A : Subalgebra k K) (q : PrimeSpectrum A) : Localization.AtPrime q.asIdeal →+* K :=
  IsLocalization.lift (M := q.asIdeal.primeCompl) (g := A.val.toRingHom) (w350494 q)

def w490211 : Localization.AtPrime (w797221 K).asIdeal →+* K :=
  IsLocalization.lift (M := (w797221 K).asIdeal.primeCompl) (g := RingHom.id K) fun s =>
    isUnit_iff_ne_zero.mpr fun h => s.2 (by
      have h' : (s : K) = 0 := h
      simp only [h']
      exact Ideal.zero_mem _)

def w430987 {X : Scheme.{0}} (η : Spec (CommRingCat.of K) ⟶ X) (hη : w029298 η) (x : X) :
    X.presheaf.stalk x →+* K :=
  w490211.comp ((X.presheaf.stalkSpecializes (hη x)) ≫ η.stalkMap (w797221 K) ≫
    (Spec.stalkIso _ _).hom).hom

def w787969 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  Ideal.span {r | ∃ (U : X.affineOpens) (hx : x ∈ U.1) (a : Γ(X, U.1)), a ∈ I.ideal U ∧
    (X.presheaf.germ U.1 x hx).hom a = r}

theorem w870026 (A : Subalgebra k K) (q : PrimeSpectrum A) (a : A) :
    w087923 A q (algebraMap A _ a) = a :=
  IsLocalization.lift_eq _ _

end w439130.w772194.v795747.w403019
