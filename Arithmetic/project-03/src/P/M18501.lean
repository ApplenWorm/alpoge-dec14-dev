import P.M82723

namespace v790910.v739701

open w217432 CategoryTheory AlgebraicGeometry Limits MonObj

theorem w463656 {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (g : S →+* T)
    (f : R →+* S) : w756521 g ≫ w756521 f = w756521 (g.comp f) := by
  simp only [w756521, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

section
variable {K F R : Type} [Field K] [Field F] [CommRing R]

theorem w866809 {A : w589644 K} {i : K →+* R} (P : w300491 A i) : P.v207258 ≫ A.X.hom = w756521 i :=
  Over.w P.hom

variable {i : K →+* F} {a : K →+* R} {b : F →+* R}
end

variable {K F : w870640}
end v790910.v739701
