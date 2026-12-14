import P.M86570

namespace w595962.v240081.w064460

open w807688

theorem w667823 {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (e : w340002 →+* ℂ) :
    ∃ φ : F →+* w340002, e.comp φ = ψ := by
  let : Algebra w340002 ℂ := e.toAlgebra
  have hmem : ∀ x : F, ψ x ∈ e.range := by
    intro x
    have hx : IsIntegral ℚ (ψ x) :=
      (Algebra.IsIntegral.isIntegral (R := ℚ) x).map ψ.toRatAlgHom
    have hx' : IsIntegral w340002 (ψ x) := hx.tower_top
    exact minpoly.mem_range_of_degree_eq_one w340002 (ψ x)
      (IsAlgClosed.degree_eq_one_of_irreducible w340002 (minpoly.irreducible hx'))
  let σ : w340002 ≃+* e.range :=
    RingEquiv.ofBijective e.rangeRestrict
      ⟨fun a b h => e.injective (congrArg Subtype.val h), e.rangeRestrict_surjective⟩
  refine ⟨σ.symm.toRingHom.comp (ψ.codRestrict e.range hmem), ?_⟩
  ext x
  exact congrArg Subtype.val (σ.apply_symm_apply ⟨ψ x, hmem x⟩)

end w595962.v240081.w064460
