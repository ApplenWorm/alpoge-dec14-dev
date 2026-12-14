module
public import P.M40813
public import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace w439130.w611278.w681870
open NumberField Module

namespace w654503

variable {K L : Type} [Field K] [Field L]

public theorem w181075 [Algebra K L] [NumberField K] [NumberField L] {L₁ : Type} [Field L₁]
    [NumberField L₁] (a : K →+* L₁) : ∃ (L₂ : Type) (_ : Field L₂) (_ : NumberField L₂) (i : L →+* L₂)
      (i₁ : L₁ →+* L₂), i.comp (algebraMap K L) = i₁.comp a := by
  letI : Algebra K (AlgebraicClosure L₁) := ((algebraMap L₁ (AlgebraicClosure L₁)).comp a).toAlgebra
  let σ : L →ₐ[K] AlgebraicClosure L₁ := IsAlgClosed.lift
  let w508076 := σ.toRingHom.toRatAlgHom
  let w182018 := (algebraMap L₁ (AlgebraicClosure L₁)).toRatAlgHom
  haveI : FiniteDimensional ℚ w508076.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField w508076).toLinearEquiv
  haveI : FiniteDimensional ℚ w182018.fieldRange :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField w182018).toLinearEquiv
  let F := w508076.fieldRange ⊔ w182018.fieldRange
  haveI : NumberField F := { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ F).injective }
  refine ⟨F, inferInstance, inferInstance,
    σ.toRingHom.codRestrict F.toSubfield fun x => (le_sup_left : w508076.fieldRange ≤ F) ⟨x, rfl⟩,
    (algebraMap L₁ (AlgebraicClosure L₁)).codRestrict F.toSubfield
      fun x => (le_sup_right : w182018.fieldRange ≤ F) ⟨x, rfl⟩, ?_⟩
  ext x
  exact σ.commutes x

theorem w122022 [Algebra K L] [NumberField K] [NumberField L] [FiniteDimensional K L]
    (t : K →+* ℂ) :
    Nat.card {s : L →+* ℂ // s.comp (algebraMap K L) = t} = finrank K L := by
  letI : Algebra K ℂ := t.toAlgebra
  rw [← AlgHom.card K L ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun s => { s.1 with commutes' := fun x => congrArg (· x) s.2 }
      invFun := fun σ => ⟨σ.toRingHom, RingHom.ext σ.commutes⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

public theorem w946352 [Algebra K L] [NumberField K] [NumberField L] [IsScalarTower ℚ K L]
    [FiniteDimensional K L] (F : (K →+* ℂ) → ℝ) :
    (∑ s : L →+* ℂ, F (s.comp (algebraMap K L))) / finrank ℚ L = (∑ t, F t) / finrank ℚ K := by
  classical
  have hsum : ∑ s : L →+* ℂ, F (s.comp (algebraMap K L)) = finrank K L * ∑ t, F t := by
    rw [← Finset.sum_fiberwise Finset.univ (fun s : L →+* ℂ => s.comp (algebraMap K L)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => F t) fun s hs => by rw [(Finset.mem_filter.1 hs).2],
      Finset.sum_const, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, w122022,
      nsmul_eq_mul]
  have w713276 : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [hsum, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul, mul_comm (finrank ℚ K : ℝ),
    mul_div_mul_left _ _ w713276]

end w654503

end w439130.w611278.w681870
