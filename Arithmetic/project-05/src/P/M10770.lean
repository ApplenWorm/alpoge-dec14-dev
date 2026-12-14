module
public import P.M18343

@[expose] public section

namespace w387988

theorem w180387 {G : Finset ℕ} {a b W N : ℕ} (hW : 0 < W) (hG : G ⊆ Finset.Ico a b)
    (hcard : (N - 1) * ((b - a) / W + 1) < G.card) :
    ∃ j, a ≤ j ∧ N ≤ (G.filter (fun i => j ≤ i ∧ i < j + W)).card := by
  classical
  by_contra h
  push Not at h
  set T := Finset.range ((b - a) / W + 1) with hT
  have hsub : G ⊆ T.biUnion (fun t => G.filter (fun i => a + W * t ≤ i ∧ i < a + W * t + W)) := by
    intro i hi
    have hab := Finset.mem_Ico.mp (hG hi)
    rw [Finset.mem_biUnion]
    refine ⟨(i - a) / W, ?_, ?_⟩
    · rw [hT, Finset.mem_range, Nat.lt_succ_iff]
      exact Nat.div_le_div_right (by omega)
    · rw [Finset.mem_filter]
      have h1 : W * ((i - a) / W) ≤ i - a := Nat.mul_div_le (i - a) W
      have h2 : i - a < W * ((i - a) / W + 1) := Nat.lt_mul_div_succ (i - a) hW
      rw [Nat.mul_succ] at h2
      exact ⟨hi, by omega, by omega⟩
  have hle : ∀ t ∈ T, (G.filter (fun i => a + W * t ≤ i ∧ i < a + W * t + W)).card ≤ N - 1 := by
    intro t _
    have := h (a + W * t) (by omega)
    omega
  have := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ hle))
  rw [hT, Finset.card_range, smul_eq_mul] at this
  rw [mul_comm] at this
  omega

end w387988
