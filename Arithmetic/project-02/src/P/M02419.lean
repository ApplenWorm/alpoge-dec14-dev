import P.M83051
import P.M32220

namespace w439130.w902588

theorem v211053.w771113 {k F : Type} [Field k] [Field F] [Algebra k F] (D : v211053 k F) :
    D.v957260 = (-D).w438562 - D.w438562 := by
  unfold v211053.v957260 v211053.w438562
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem w500126 : w906768 := by
  intro w883164 w512847 hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : v964276 k (algebraMap k F c) = 0 := by
      ext P
      rw [v432712 w512847 ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : v964276 k a⁻¹ = -v964276 k a := by
    ext P
    rw [v432712 w512847 (inv_ne_zero ha), Finsupp.neg_apply, v432712 w512847 ha, P.w926864 hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [v211053.w771113, ← hneg, (w883164 k F a⁻¹ hinv).2, (w883164 k F a hcst).2, hadj]
  ring

end w439130.w902588
