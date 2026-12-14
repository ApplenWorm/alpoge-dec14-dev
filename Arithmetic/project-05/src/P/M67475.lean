import P.M82585

namespace w439130.v861911.v006515

namespace w484190

theorem w925880 (q D : ℕ) (μ : Fin q →₀ ℕ) : μ ∈ w111896 q D ↔ μ.degree = D := by
  rw [w111896, Finset.mem_map_equiv, Finset.Nat.mem_antidiagonalTuple, Finsupp.degree_eq_sum]
  rfl

theorem w986655 (q' D : ℕ) :
    Set.InjOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
      (Finset.Nat.antidiagonalTuple (q' + 1) D) := by
  intro v w573381 w hw hvw
  simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple,
    Fin.sum_univ_castSucc] at w573381 hw
  have w332889 : ∀ i : Fin q', v i.castSucc = w i.castSucc := fun i => congrFun hvw i
  have hsum : ∑ i : Fin q', v i.castSucc = ∑ i : Fin q', w i.castSucc :=
    Finset.sum_congr rfl fun i _ => w332889 i
  funext i
  refine Fin.lastCases ?_ (fun j => w332889 j) i
  omega

theorem w719186 (q' D : ℕ) :
    (Finset.Nat.antidiagonalTuple (q' + 1) D).card ≤ (D + 1) ^ q' := by
  have h := Finset.card_le_card_of_injOn (fun v : Fin (q' + 1) → ℕ => fun i : Fin q' => v i.castSucc)
    (t := Fintype.piFinset fun _ : Fin q' => Finset.range (D + 1)) ?_ (w986655 q' D)
  · simpa [Fintype.card_piFinset] using h
  · intro v w573381
    simp only [Finset.mem_coe, Finset.Nat.mem_antidiagonalTuple] at w573381
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have := Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i.castSucc)
    omega

end w484190

open w484190 in
theorem w250784 : w484190 := by
  intro q D
  refine ⟨w925880 q D, fun hq => ?_⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [w111896, Finset.card_map, Nat.add_sub_cancel]
  exact w719186 q' D

end w439130.v861911.v006515
