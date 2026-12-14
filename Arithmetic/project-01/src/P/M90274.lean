module
public import P.M48802
public import Mathlib.SetTheory.Cardinal.Subfield
public import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

noncomputable section
open w439130.w611278.v274497 w439130.w611278.Dual NumberField IntermediateField Polynomial
open scoped NNReal
namespace w439130.w611278.v274497.v782823

variable [Algebra w687479 ℂ]

omit [Algebra w687479 ℂ] in
theorem w827542 (K : w186652) [NumberField K] : Countable K :=
  Finsupp.Countable.of_moduleFinite (R := ℚ)

omit [Algebra w687479 ℂ] in
theorem w384150 {S : Set ℂ} (hS : S.Countable) : Countable (Subfield.closure S) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Subfield.cardinalMk_closure_le_max S).trans (max_le ?_ le_rfl)
  exact Cardinal.mk_le_aleph0_iff.2 hS.to_subtype

theorem w805293 {J : Type} {t : J → ℂ} (ht : AlgebraicIndependent w687479 t)
    (a : J → w687479) {b : w687479} (hb : b ≠ 0) :
    AlgebraicIndependent w687479 fun j => algebraMap w687479 ℂ (a j) + algebraMap w687479 ℂ b * t j := by
  set f : J → MvPolynomial J w687479 := fun j =>
    MvPolynomial.C (a j) + MvPolynomial.C b * MvPolynomial.X j
  set g : J → MvPolynomial J w687479 := fun j =>
    MvPolynomial.C (-(a j / b)) + MvPolynomial.C b⁻¹ * MvPolynomial.X j
  have hgf : ∀ p, MvPolynomial.bind₁ g (MvPolynomial.bind₁ f p) = p := by
    intro p
    have hX : (fun j => MvPolynomial.bind₁ g (f j)) = MvPolynomial.X := by
      funext j
      simp only [f, g, map_add, map_mul, MvPolynomial.bind₁_C_right, MvPolynomial.bind₁_X_right]
      rw [mul_add, ← add_assoc, ← MvPolynomial.C_mul, ← map_add, ← mul_assoc, ← MvPolynomial.C_mul,
        mul_inv_cancel₀ hb, map_one, one_mul]
      field_simp
      simp
    rw [MvPolynomial.bind₁_bind₁, hX, MvPolynomial.bind₁_X_left, AlgHom.id_apply]
  rw [algebraicIndependent_iff]
  intro p hp
  have h0 : MvPolynomial.aeval t (MvPolynomial.bind₁ f p) = 0 := by
    rw [MvPolynomial.aeval_bind₁]
    convert hp using 2
    ext j
    simp [f]
  rw [← hgf p, ht.eq_zero_of_aeval_eq_zero _ h0, map_zero]

theorem w635454 (hD : w603376) {J : Type} {T : J → ℂ}
    (hT : AlgebraicIndependent w687479 T) (c : J → ℂ) :
    ∃ D : Derivation w687479 ℂ ℂ, ∀ j, D (T j) = c j := by
  obtain ⟨D, -, w058356⟩ := (hD J T).1 ⊥ c (hT.extendScalars _)
  exact ⟨D, w058356⟩

end w439130.w611278.v274497.v782823
