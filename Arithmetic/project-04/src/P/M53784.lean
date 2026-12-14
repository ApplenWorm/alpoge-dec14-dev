module
public import P.M25322
public import P.M56351
public import P.M77929

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

theorem w134660 : w048152 := by
  intro p _ J d w513829 hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, w110566, w439717, w885130, w257722, w027914, w453669⟩ := w903213.w163532 w513829 hp
  refine ⟨⟨K, w110566, w439717⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, w503992 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          w503992 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have w998640 : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          w503992 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (w903213.w218872 w513829 hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum w998640
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact w903213.v547905 w513829 hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨w885130, w257722, w027914⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact w903213.w910776 w513829 hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 w424745 w890153
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := w903213.w061082 w513829 hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using w453669 y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          w903213.w919375 w513829 hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, w424745⟩, (w903213.w745249 hy _).1 w890153⟩
    · exact ⟨1 + J, by simp, w903213.w264156 w513829 ha⟩

end w387988.v622112
