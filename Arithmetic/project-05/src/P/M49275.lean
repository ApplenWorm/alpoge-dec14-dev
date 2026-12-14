module
public import P.M60889

@[expose] public section

namespace w439130.w409989

open Finset

theorem w382107 : w431022 := by
  intro s k
  induction k generalizing s with
  | zero =>
    intro _ hs
    exact ⟨∅, empty_subset _, rfl, by simpa using Finset.one_le_prod hs⟩
  | succ k ih =>
    intro hcard hs
    have w713276 : s.Nonempty := card_pos.1 (by omega)
    have ha : s.min' w713276 ∈ s := min'_mem s w713276
    have hle : ∀ p ∈ s, s.min' w713276 ≤ p := fun p hp => min'_le s p hp
    obtain ⟨t, w082701, htc⟩ := exists_subset_card_eq (s := s.erase (s.min' w713276)) (n := 3)
      (by rw [card_erase_of_mem ha]; omega)
    obtain ⟨v, hvs, hvc, hvp⟩ := ih ((s.erase (s.min' w713276)) \ t)
      (by rw [card_sdiff_of_subset w082701, card_erase_of_mem ha]; omega)
      (fun p hp => hs p (mem_of_mem_erase (mem_sdiff.1 hp).1))
    have hav : s.min' w713276 ∉ v := fun h => by simpa using (mem_sdiff.1 (hvs h)).1
    refine ⟨insert (s.min' w713276) v, insert_subset ha
      (hvs.trans (sdiff_subset.trans (erase_subset _ _))), by rw [card_insert_of_notMem hav, hvc], ?_⟩
    have h3 : s.min' w713276 ^ 3 ≤ ∏ p ∈ t, p := by
      calc s.min' w713276 ^ 3 = ∏ _p ∈ t, s.min' w713276 := by simp [htc]
        _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => hle p (mem_of_mem_erase (w082701 hp))
    rw [prod_insert hav, mul_pow, ← mul_prod_erase s _ ha, ← prod_sdiff w082701]
    calc s.min' w713276 ^ 4 * (∏ p ∈ v, p) ^ 4
        ≤ s.min' w713276 * (s.min' w713276 ^ 3 * ∏ p ∈ (s.erase (s.min' w713276)) \ t, p) := by
          rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_left _ hvp
      _ ≤ s.min' w713276 * ((∏ p ∈ (s.erase (s.min' w713276)) \ t, p) * ∏ p ∈ t, p) := by
          rw [mul_comm (∏ p ∈ (s.erase (s.min' w713276)) \ t, p)]; gcongr

end w439130.w409989
