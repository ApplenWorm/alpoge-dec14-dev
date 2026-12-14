module
public import P.M91794

@[expose] public section

namespace w387988.w167031

theorem w180034 : w175491 := by
  intro m P hP
  let f : MvPolynomial (Fin m) ℚ →+* FractionRing (MvPolynomial (Fin m) ℚ ⧸ P) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk P)
  have hf (p : MvPolynomial (Fin m) ℚ) : f p = 0 ↔ p ∈ P := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin m) ℚ ⧸ P) _)
  have := algebraRat.charZero (FractionRing (MvPolynomial (Fin m) ℚ ⧸ P))
  refine ⟨_, inferInstance, inferInstance, f.toRatAlgHom, ?_, fun z ↦ ?_⟩
  · ext p
    exact hf p
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin m) ℚ ⧸ P) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨a, b, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (R := MvPolynomial (Fin m) ℚ ⧸ P) hy, rfl⟩

end w387988.w167031
