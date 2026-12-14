import P.M06462
import P.M82723
import P.M93374

namespace v790910

open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain w217432
section Points
variable {F R R' : Type} [CommRing F] [CommRing R] [CommRing R']

end Points

section Points
variable {F R R' : Type} [Field F] [CommRing R] [CommRing R']

end Points

variable {K F : w870640}

def w921563 {A : w589644 K} {B : w589644 F} (φ : w207321 A →+ w207321 B) : Prop :=
  ∃ f : pullback A.X.hom (w756521 (algebraMap K w340002)) ⟶ B.X.left,
    f ≫ B.X.hom = pullback.snd _ _ ≫ w756521 (algebraMap F w340002) ∧
    ∀ (P : w207321 A) (s : Spec (.of w340002) ⟶ pullback A.X.hom (w756521 (algebraMap K w340002))),
      s ≫ pullback.fst _ _ = P.v207258 → s ≫ pullback.snd _ _ = 𝟙 _ → (φ P).v207258 = s ≫ f

structure w501307 {A B : w589644 K} (φ : w207321 A →+ w207321 B) : Prop where
  alg : w921563 φ
  smul : ∀ (g : v419327 K) P, φ (g • P) = g • φ P

attribute [instance] v200799.prime

variable [NumberField K]
end v790910
