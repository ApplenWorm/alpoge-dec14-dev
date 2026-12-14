import P.M93374

namespace w217432.w007409

open CategoryTheory AlgebraicGeometry MonObj
variable {F Ω : Type} [Field F] [Field Ω] {A B : w589644 F} {i : F →+* Ω}

noncomputable def w670872 (ψ : v050344 (Set.range i)) :
    Over.mk (Spec.map (CommRingCat.ofHom i)) ⟶ Over.mk (Spec.map (CommRingCat.ofHom i)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (ψ.1 : Ω →+* Ω))) (by
    simp only [Over.mk_left, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext fun z => ψ.2 _ ⟨z, rfl⟩)

noncomputable def v089970 (A : w589644 F) (ψ : v050344 (Set.range i)) : A.w703009 i →* A.w703009 i where
  toFun P := w670872 ψ ≫ P
  map_one' := MonObj.comp_one _
  map_mul' := MonObj.comp_mul _

theorem w786641 (ψ : v050344 (Set.range i)) {P Q : A.w703009 i} : w492574 ψ.1 P Q ↔ v089970 A ψ P = Q :=
  ⟨fun h => Over.OverMorphism.ext h, fun h => by subst h; rfl⟩

variable (l : ℕ) [hl : Fact l.Prime] {d : ℕ}
end w217432.w007409
