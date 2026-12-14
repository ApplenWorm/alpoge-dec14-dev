import P.M07611
import P.M10993

namespace w439130.w285463
open w705092 w845435 MvPolynomial IntermediateField

def w878431 : Prop := ∀ G : MvPolynomial (Fin 2) w340002, w650212 G ↔ Irreducible G ∧
  ∃ (C : w285463 w340002) (x y : C.field), Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.w236986

theorem w141246 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (g : ℕ) : w845435.w541206 Ω g ↔ w563048.V.w541206 w340002 Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span w340002 {f : Ω | ∀ v : w877358 Ω, v.1 f ≤ WithZero.exp (D v)} = w563048.V.w169090 (k := w340002) D from
      (w563048.V.w169090 (k := w340002) D).span_eq]
    rfl

theorem w051918 {Ω : Type} [Field Ω] [Algebra w340002 Ω] {G : MvPolynomial (Fin 2) w340002} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental w340002 x) (top : w340002⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : v510282 w340002 Ω := by
  have alg : IsAlgebraic w340002⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent w340002 ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin w340002 (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent w340002 ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : w340002⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective w340002 (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem w246724 (T : w798481) : w878431 := fun G => and_congr_right fun w403806 => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : w199692 w340002 Ω := ⟨w051918 w403806.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one w340002 a
        (IsAlgClosed.degree_eq_one_of_irreducible w340002 (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.w101694 w340002 Ω fn
    have h := (T.transport w340002 _ _ e.symm _).1 (T.w395860 w340002 C).2.2.1
    have := w123913 h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[w340002] Ω)), ?_, e.injective ?_,
      two.trans (((w141246 g).1 gen).eq.trans (w985665 T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[w340002] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[w340002] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.w395860 w340002 C).2.2.1
    have := w123913 h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (w141246 _).2 (w985665 T.standard h ▸ w563048.V.w394388)⟩

end w439130.w285463
