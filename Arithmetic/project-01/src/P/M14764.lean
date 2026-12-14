import Mathlib
set_option autoImplicit false

namespace w803620.w234566
open IntermediateField Set
variable {k K W : Type} [Field k] [Field K] [Field W] [Algebra k K] [Algebra k W]
theorem fin [Finite (W ≃ₐ[k] W)] (h : (range fun φ : W →ₐ[k] K => φ.fieldRange).Finite) : Finite (W →ₐ[k] K) := by
  refine finite_univ_iff.1 (Set.Finite.of_finite_fibers (fun φ : W →ₐ[k] K => φ.fieldRange) (image_univ.symm ▸ h) ?_)
  rintro _ ⟨φ₀, -, rfl⟩
  refine (finite_range fun σ : W ≃ₐ[k] W => φ₀.comp σ).subset fun φ m => ⟨φ.equivFieldRange.trans ((equivOfEq m.2).trans φ₀.equivFieldRange.symm), AlgHom.ext fun x => ?_⟩
  exact congrArg Subtype.val (φ₀.equivFieldRange.apply_symm_apply (equivOfEq m.2 (φ.equivFieldRange x)))
theorem v704198 (e : W ≃ₐ[k] K) (h : (⊤ : IntermediateField k W).FG) : (⊤ : IntermediateField k K).FG :=
  have := fg_top_iff.1 h
  fg_top_iff.2 (.of_surjective e.toAlgHom e.surjective)
theorem v784864 (e : W ≃ₐ[k] K) : Algebra.IsAlgebraic (adjoin k (range e.toAlgHom)) K :=
  ⟨fun z => isAlgebraic_algebraMap (⟨z, subset_adjoin _ _ (e.surjective z)⟩ : adjoin k (range e.toAlgHom))⟩
end w803620.w234566
