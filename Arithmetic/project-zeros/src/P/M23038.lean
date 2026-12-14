module

public import P.M64843

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem w414597 {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hρ : ρ.IsIrreducible) :
    ∃ f : Representation.IntertwiningMap ρ (Representation.ofMulAction ℂ G G), f ≠ 0 := by
  classical
  obtain ⟨v, w573381⟩ : ∃ v : V, v ≠ 0 := by
    by_contra h
    push_neg at h
    haveI : Subsingleton V := ⟨fun a b => by rw [h a, h b]⟩
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ w573381
  let F : V →ₗ[ℂ] MonoidAlgebra ℂ G :=
    { toFun := fun w => MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => φ (ρ g⁻¹ w))
      map_add' := fun a b => by
        apply MonoidAlgebra.coeff_injective
        ext g
        simp [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_add]
      map_smul' := fun c a => by
        apply MonoidAlgebra.coeff_injective
        ext g
        simp [MonoidAlgebra.coeff_ofCoeff, MonoidAlgebra.coeff_smul] }
  have hF : ∀ w g, (F w).coeff g = φ (ρ g⁻¹ w) := fun w g => by
    simp [F, MonoidAlgebra.coeff_ofCoeff]
  refine ⟨F.intertwiningMap_of_isIntertwiningMap ρ (Representation.ofMulAction ℂ G G)
    (fun h w => ?_), fun h0 => hφ ?_⟩
  · apply MonoidAlgebra.coeff_injective
    ext x
    rw [Representation.coeff_ofMulAction, hF, hF, ← Module.End.mul_apply, ← map_mul, smul_eq_mul,
      mul_inv_rev, inv_inv]
  · have h1 := congrArg (fun f : Representation.IntertwiningMap ρ
      (Representation.ofMulAction ℂ G G) => (f v).coeff 1) h0
    simp only [LinearMap.toIntertwiningMap, Representation.IntertwiningMap.coe_zero,
      Pi.zero_apply, MonoidAlgebra.coeff_zero, Finsupp.coe_zero] at h1
    rw [hF, inv_one, map_one, Module.End.one_apply] at h1
    exact h1

end

end w920300.w842245
