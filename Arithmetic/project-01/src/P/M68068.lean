import P.M77920
import P.M15561
import P.M06476
import P.M39144

open w217432 v790910 w242173.K w123946 Matrix Module
noncomputable section
namespace w357067.w664428

variable {K M L : w870640} [NumberField K] [NumberField M] [NumberField L] {A : w589644 K} {e : w340002 →+* ℂ}
  {ε : ℚ → w340002} {g l : ℕ} {π : w811617 (Fin g) →+ v790910.w207321 A} {n ι : Type} [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → w811617 n →ₗ[ℚ] w811617 (Fin g)}

theorem w634685 {N g : ℕ} (w314287 : N ≠ 0) : {y : w811617 (Fin g) ⧸ w123946.w829584 (Fin g) | N • y = 0}.Finite ∧
    {y : w811617 (Fin g) ⧸ w123946.w829584 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : w811617 (Fin g) ⧸ w123946.w829584 (Fin g) | N • y = 0} ⊆
      Set.range fun b : w529675 (Fin g) N => (w837989 b : w811617 (Fin g) ⧸ w123946.w829584 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := w938414.w831976 w314287 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end w357067.w664428

end
