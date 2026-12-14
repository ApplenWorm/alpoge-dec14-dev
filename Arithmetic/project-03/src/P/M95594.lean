module
public import P.M53808

@[expose] public section

namespace w439130.w165611

namespace w008676

theorem w529061 {K : Type} [Field K] [CharZero K] [DecidableEq K] {m : ℕ} (N : ℕ) {l : Fin (m + 1) → K} (hl : l ≠ 0) :
    ((Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (N + 1)).filter
      fun c : Fin (m + 1) → ℕ => ∑ i, (c i : K) * l i = 0).card ≤ (N + 1) ^ m := by
  obtain ⟨j, hj⟩ : ∃ j, l j ≠ 0 := Function.ne_iff.1 hl
  have split : ∀ c : Fin (m + 1) → ℕ, ∑ i, (c i : K) * l i =
      (c j : K) * l j + ∑ k, (c (j.succAbove k) : K) * l (j.succAbove k) :=
    fun c => Fin.sum_univ_succAbove _ j
  calc _ ≤ (Fintype.piFinset fun _ : Fin m => Finset.range (N + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun (c : Fin (m + 1) → ℕ) (k : Fin m) => c (j.succAbove k)) ?_ ?_
        · intro c hc
          simp only [Finset.coe_filter, Fintype.mem_piFinset, Set.mem_ofPred_eq, Finset.mem_coe] at hc ⊢
          exact fun k => hc.1 _
        · intro c hc c' hc' h
          simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc hc'
          have h' : ∀ k, c (j.succAbove k) = c' (j.succAbove k) := fun k => congrFun h k
          funext i
          rcases Fin.eq_self_or_eq_succAbove j i with rfl | ⟨k, rfl⟩
          · have e := hc.2.trans hc'.2.symm
            rw [split, split] at e
            simp only [h'] at e
            exact Nat.cast_injective (mul_right_cancel₀ hj (add_right_cancel e))
          · exact h' k
    _ = (N + 1) ^ m := by rw [Fintype.card_piFinset_const, Finset.card_range]

end w008676

theorem w044963 : w008676 := by
  intro K _ _ n N L hL hcard
  classical
  cases n with
  | zero => exact ⟨0, fun i => i.elim0, fun l hl => absurd (Subsingleton.elim l 0) (hL l hl)⟩
  | succ m =>
    let G := Fintype.piFinset fun _ : Fin (m + 1) => Finset.range (N + 1)
    let B := L.biUnion fun l => G.filter fun c : Fin (m + 1) → ℕ => ∑ i, (c i : K) * l i = 0
    have hB : B.card < G.card := by
      have hpos : 0 < (N + 1) ^ m := by positivity
      calc B.card ≤ ∑ l ∈ L, (G.filter fun c : Fin (m + 1) → ℕ => ∑ i, (c i : K) * l i = 0).card := Finset.card_biUnion_le
        _ ≤ ∑ _l ∈ L, (N + 1) ^ m := Finset.sum_le_sum fun l hl => w008676.w529061 N (hL l hl)
        _ = L.card * (N + 1) ^ m := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ N * (N + 1) ^ m := Nat.mul_le_mul_right _ hcard
        _ < (N + 1) ^ (m + 1) := by rw [pow_succ]; nlinarith
        _ = G.card := by rw [Fintype.card_piFinset_const, Finset.card_range]
    obtain ⟨c, w344235, w536415⟩ := Finset.exists_mem_notMem_of_card_lt_card hB
    refine ⟨c, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 w344235 i)), fun l hl h => w536415 ?_⟩
    exact Finset.mem_biUnion.2 ⟨l, hl, Finset.mem_filter.2 ⟨w344235, h⟩⟩

end w439130.w165611
