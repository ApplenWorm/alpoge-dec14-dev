import P.M98976
import P.M89297
import P.M66894
import P.M18501

namespace v790910.w588463

open w217432 CategoryTheory AlgebraicGeometry Limits MonObj
variable {K F : w870640} {A : w589644 K} {B : w589644 F}

noncomputable abbrev w199037 (A : w589644 K) : Scheme.{0} :=
  pullback A.X.hom (w756521 (algebraMap K w340002))

instance : IsIntegral (w199037 A) :=
  GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)

variable {Ω Ω' : Type} [CommRing Ω] [CommRing Ω'] {a : K →+* Ω} {b : F →+* Ω}

def v127432 (x : spec a ⟶ A.X) : w300491 A a := Additive.ofMul x

theorem w433683 (K : w870640) : (RingHom.id w340002).comp (algebraMap K w340002) = algebraMap K w340002 := rfl

noncomputable def v762676 (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a) (P : w300491 A a) :
    Spec (.of Ω) ⟶ w199037 A :=
  pullback.lift P.v207258 (w756521 e) (by rw [v739701.w866809, v739701.w463656, ha])

@[reassoc] theorem w042697 (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a) (P : w300491 A a) :
    v762676 e ha P ≫ pullback.fst _ _ = P.v207258 := pullback.lift_fst _ _ _

@[reassoc] theorem w270225 (e : w340002 →+* Ω) (ha : e.comp (algebraMap K w340002) = a) (P : w300491 A a) :
    v762676 e ha P ≫ pullback.snd _ _ = w756521 e := pullback.lift_snd _ _ _

theorem w193968 (R : Type) [CommRing R] : w756521 (RingHom.id R) = 𝟙 _ := by simp [w756521]

variable {φ φ' : w207321 A →+ w207321 B}
section Add
variable {T : Scheme.{0}} (t : T ⟶ Spec (.of w340002))

noncomputable def w700363 {e : w340002 →+* Ω} (ha : e.comp (algebraMap K w340002) = a)
    (s : Spec (.of Ω) ⟶ T) (hs : s ≫ t = w756521 e) :
    spec a ⟶ Over.mk (t ≫ w756521 (algebraMap K w340002)) :=
  Over.homMk s (by
    change s ≫ t ≫ _ = w756521 a
    rw [reassoc_of% hs, v739701.w463656, ha])

end Add

end v790910.w588463
