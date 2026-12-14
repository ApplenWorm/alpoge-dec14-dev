import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

theorem w946959 : w243816 := by
  intro k V I _ _ _ _ r v J h
  obtain ⟨φ, h1, h2⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    fun p => Finset.univ.filter fun l => J p (v l) ≠ 0).1 fun s => by
      set N := s.biUnion fun p => Finset.univ.filter fun l => J p (v l) ≠ 0 with hN
      have := finrank_le_of_span_eq_top (R := k) (v := fun (l : N) (p : s) => J p (v l)) (top_le_iff.1 fun t _ => by
        obtain ⟨y, hy, ht⟩ := h (Function.extend Subtype.val t 0)
        obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
        have : t = ∑ l, a l • fun p : s => J p (v l) := funext fun p => by
          simpa [Subtype.val_injective.extend_apply] using (ht p).symm
        rw [this]
        refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
        by_cases hl : l ∈ N
        · exact Submodule.subset_span ⟨⟨l, hl⟩, rfl⟩
        · rw [show (fun p : s => J p (v l)) = 0 from funext fun p => by_contra fun h0 =>
            hl (Finset.mem_biUnion.2 ⟨p.1, p.2, by simpa using h0⟩)]
          exact Submodule.zero_mem _)
      simpa using this
  exact ⟨φ, h1, fun p => by simpa using h2 p⟩

end w439130.w902588.v878938
