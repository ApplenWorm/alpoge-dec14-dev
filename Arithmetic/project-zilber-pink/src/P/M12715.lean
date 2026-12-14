import P.M57893

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.L
open Matrix Module

theorem w204442 {n M : ℕ} {A B : w427199 n ℤ} (C : w427199 n ℤ) (h : w217210 M A B) : w217210 M (C * A) (C * B) := fun i j => by
  rw [← mul_sub, mul_apply]
  exact Finset.dvd_sum fun k _ => (h k j).mul_left _
theorem w963817 {n : ℕ} (γ δ : w473129 n) (S : Set (w295602 n ℝ)) : v089970 (γ * δ) '' S = v089970 γ '' (v089970 δ '' S) := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  rw [v089970, v089970, v089970, mulVec_mulVec, ← w283727]
theorem v834731 {n : ℕ} (S : Set (w295602 n ℝ)) : v089970 1 '' S = S :=
  (Set.image_congr fun x _ => (congrArg (· *ᵥ x) w533388).trans (one_mulVec x)).trans S.image_id'

theorem w229411 : F.w249175 := by
  refine fun D M => ⟨fun γ => ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩, fun γ h => ⟨(rank_of_isUnit _
    ⟨⟨_, _, (w619373 γ).1, (w619373 γ).2⟩, rfl⟩).trans (Fintype.card_fin _), rfl, w787498 h, fun y a => h.2.le ⟨y, a, ?_⟩⟩⟩
  · induction h using Subgroup.closure_induction with
    | mem _ h => exact h
    | one => exact ⟨⟨fun x => by simp, v834731 _⟩, fun i j => by simp⟩
    | mul γ δ _ _ h h' => exact ⟨⟨w954675.mul h.1.1 h'.1.1, by rw [w963817, h'.1.2, h.1.2]⟩, fun i j => by
        simpa using dvd_add (w204442 γ.1 h'.2 i j) (h.2 i j)⟩
    | inv γ _ h => exact ⟨⟨w954675.v308409 h.1.1 γ.mul_inv, (congrArg _ h.1.2.symm).trans (by
        rw [← w963817, inv_mul_cancel, v834731])⟩, fun i j => by
        have := w204442 γ⁻¹.1 h.2 i j
        rwa [γ.inv_mul, mul_one, Matrix.sub_apply, dvd_sub_comm] at this⟩
  · exact congrArg (· *ᵥ y) (Matrix.ext fun i j => (Rat.cast_intCast _).symm)

end w581521.L
