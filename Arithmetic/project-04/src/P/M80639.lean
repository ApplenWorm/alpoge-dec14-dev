module
public import P.M51476
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

namespace w387988.w167031

open MvPolynomial Module

theorem w590821 : w665617 := by
  intro hF hV hC K _ _ ψ hψ
  let : Algebra (MvPolynomial (Fin 2) ℚ) K := ψ.toRingHom.toAlgebra
  have : IsScalarTower ℚ (MvPolynomial (Fin 2) ℚ) K :=
    IsScalarTower.of_algebraMap_eq' ψ.comp_algebraMap.symm
  have : FaithfulSMul (MvPolynomial (Fin 2) ℚ) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 ((RingHom.injective_iff_ker_eq_bot _).2 hψ.1)
  have : IsFractionRing (MvPolynomial (Fin 2) ℚ) K := IsFractionRing.of_field _ _ fun z ↦ by
    obtain ⟨a, b, -, rfl⟩ := hψ.2 z
    exact ⟨a, b, rfl⟩
  choose w107538 w197245 using fun a : Fin 2 ↦ hF ℚ _ K (pderiv a)
  have hX : ∀ a b, w107538 a (ψ (X b)) = if a = b then 1 else 0 := fun a b ↦ by
    rw [show w107538 a (ψ (X b)) = ψ (pderiv a (X b)) from w197245 a (X b), pderiv_X]
    obtain rfl | hab := eq_or_ne a b
    · simp
    · simp [hab, Ne.symm hab]
  have hli : LinearIndependent K w107538 := by
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have h := congrArg (fun D : Derivation ℚ K K ↦ D (ψ (X b))) hg
    fin_cases b <;> simpa [Fin.sum_univ_two, hX] using h
  have w217862 : ⊤ ≤ Submodule.span K (Set.range w107538) := by
    intro D _
    refine (Submodule.mem_span_range_iff_exists_fun _).2
      ⟨fun a ↦ D (ψ (X a)), (sub_eq_zero.1 (Derivation.ext fun z ↦ ?_)).symm⟩
    rw [Derivation.zero_apply]
    refine hV K _ _ ?_ z (by rw [hC 2 ⊥ K ψ hψ]; trivial)
    rintro _ ⟨b, rfl⟩
    fin_cases b <;> simp [Fin.sum_univ_two, hX]
  exact ⟨Basis.mk hli w217862, fun a b ↦ by rw [Basis.mk_apply, hX]⟩

end w387988.w167031
