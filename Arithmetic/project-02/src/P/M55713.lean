import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w593938

open scoped IntermediateField.algebraAdjoinAdjoin

theorem w424925 {F K : Type} [Field F] [Field K] [Algebra F K] (t a : K)
    (ha : IsAlgebraic F⟮t⟯ a) :
    ∃ G : MvPolynomial (Fin 2) F, G ≠ 0 ∧ MvPolynomial.aeval ![t, a] G = 0 := by
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![t, a] :=
    algebraicIndependent_iff.2 fun p hp => by
      by_contra hp0
      exact h p hp0 hp
  have w592256 := hind.transcendental_adjoin (s := {0}) (i := 1) (by simp)
  have h0 : (![t, a] '' {(0 : Fin 2)}) = {t} := by simp
  rw [h0] at w592256
  exact w592256 (by simpa using ha.restrictScalars (Algebra.adjoin F {t}))

end w593938

theorem w593938 : w735283 := by
  intro hS F _ _ C
  obtain ⟨t, ht, hfin⟩ := (hS.w345368 F C).1
  have : Algebra.IsAlgebraic F⟮t⟯ C.field := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨a, hTop⟩ := Field.exists_primitive_element F⟮t⟯ C.field
  obtain ⟨G, w736210, w292498⟩ := w593938.w424925 (F := F) t a
    (Algebra.IsAlgebraic.isAlgebraic a)
  refine ⟨G.totalDegree, ![t, a], G, ?_, w736210, w292498, le_rfl⟩
  have hadj := adjoin_adjoin_left F {t} {a}
  rw [hTop, restrictScalars_top] at hadj
  have hr : Set.range ![t, a] = {t} ∪ {a} := by
    ext x
    simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Set.mem_union, Set.mem_singleton_iff]
    constructor <;> rintro (h | h) <;> simp [h]
  rw [hr, ← hadj]

end w439130.w893729.w303889
