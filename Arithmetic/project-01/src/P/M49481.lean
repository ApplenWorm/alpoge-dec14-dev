import P.M09559
import P.M18501
import P.M82723

namespace v790910.v739701

open w217432 CategoryTheory AlgebraicGeometry Limits MonObj

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : w870640}

theorem w522096 {A : w589644 K} {B : w589644 F} {φ : w207321 A →+ w207321 B} : w921563 φ ↔
    ∃ f : Over.mk (pullback.snd A.X.hom (w756521 (algebraMap K w340002)) ≫ w756521 (algebraMap F w340002))
      ⟶ B.X, ∀ (P : w207321 A) (s : spec (algebraMap F w340002) ⟶ _),
      s.left ≫ pullback.fst _ _ = P.v207258 → s.left ≫ pullback.snd _ _ = 𝟙 _ → (φ P).hom = s ≫ f :=
  ⟨fun ⟨f, hf, h⟩ => ⟨Over.homMk f hf, fun P s h₁ h₂ => Over.OverMorphism.ext (h P s.left h₁ h₂)⟩,
    fun ⟨f, h⟩ => ⟨f.left, Over.w f, fun P s h₁ h₂ => congrArg CommaMorphism.left
      (h P (Over.homMk s ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h₂).trans (Category.id_comp _)))) h₁ h₂)⟩⟩

end v790910.v739701
