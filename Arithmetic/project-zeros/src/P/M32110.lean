import Mathlib

namespace v648205.w838313.v821188

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

private theorem w265465 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) {ι : Type*}
    (e : Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) ≃ ι) :
    ((I : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K).toAddSubgroup =
      AddSubgroup.closure (Set.range ((NumberField.basisOfFractionalIdeal K I).reindex e)) := by
  ext x
  rw [Module.Basis.range_reindex, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup,
    Submodule.mem_toAddSubgroup, NumberField.mem_span_basisOfFractionalIdeal]
  rfl

private noncomputable def v686755 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃
      Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 K)⁰ K) :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
      NumberField.fractionalIdeal_rank])

theorem w508260 (Λ M : FractionalIdeal (𝓞 K)⁰ K) (hΛ : Λ ≠ 0) (hM : M ≠ 0)
    (w155203 : M ≤ Λ) :
    ((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
        (Λ : Submodule (𝓞 K) K).toAddSubgroup).FiniteIndex ∧
      FractionalIdeal.absNorm M = (Nat.card (↥(Λ : Submodule (𝓞 K) K).toAddSubgroup ⧸
        (M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
          (Λ : Submodule (𝓞 K) K).toAddSubgroup) : ℚ) * FractionalIdeal.absNorm Λ := by
  classical
  set w871412 := Units.mk0 Λ hΛ with w583653
  set w794519 := Units.mk0 M hM with hIM
  set w038407 := (NumberField.basisOfFractionalIdeal K w871412).reindex (v686755 w871412).symm
  set bM := (NumberField.basisOfFractionalIdeal K w794519).reindex (v686755 w794519).symm
  have w218144 : |(NumberField.integralBasis K).det w038407| = FractionalIdeal.absNorm Λ :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K w871412 (v686755 w871412)
  have hNM : |(NumberField.integralBasis K).det bM| = FractionalIdeal.absNorm M :=
    NumberField.det_basisOfFractionalIdeal_eq_absNorm K w794519 (v686755 w794519)
  have hrel : (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
      (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) = |w038407.det bM| :=
    AddSubgroup.relIndex_eq_abs_det _ _ (fun x hx => w155203 hx) bM w038407
      (w265465 w794519 _) (w265465 w871412 _)
  have hmul : FractionalIdeal.absNorm M =
      (((M : Submodule (𝓞 K) K).toAddSubgroup.relIndex
        (Λ : Submodule (𝓞 K) K).toAddSubgroup : ℕ) : ℚ) * FractionalIdeal.absNorm Λ := by
    rw [hrel, ← w218144, ← hNM, ← Module.Basis.det_mul_det _ w038407 bM, abs_mul, mul_comm]
  have w646646 : FractionalIdeal.absNorm M ≠ 0 := by
    rw [Ne, FractionalIdeal.absNorm_eq_zero_iff]; exact hM
  refine ⟨?_, hmul⟩
  rw [AddSubgroup.finiteIndex_iff]
  intro h0
  apply w646646
  rw [hmul]
  change (((M : Submodule (𝓞 K) K).toAddSubgroup.addSubgroupOf
    (Λ : Submodule (𝓞 K) K).toAddSubgroup).index : ℚ) * _ = 0
  rw [h0]; simp

end v648205.w838313.v821188
