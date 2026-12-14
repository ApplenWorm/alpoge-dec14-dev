import P.M55095

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216.v568754

private theorem v791119 {W a : ℕ} (c i j : ℕ) (hW : 1024 ≤ W) (ha : a ≤ c * W ^ i) (hc : c ≤ 1024 ^ j) :
    a ≤ W ^ (i + j) := by
  rw [pow_add, mul_comm]
  exact ha.trans (Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hW j)))

theorem v725549 : w367924 := by
  intro W hW
  have h1 : 1 ≤ W := by omega
  have hp : ∀ i, 1 ≤ W ^ i := fun i => Nat.one_le_pow _ _ h1
  have mono : ∀ {i j}, i ≤ j → W ^ i ≤ W ^ j := fun h => Nat.pow_le_pow_right h1 h
  obtain ⟨m, hm⟩ : ∃ m, W ^ 18 = m + 1 := ⟨W ^ 18 - 1, by have := hp 18; omega⟩
  have hm' : m ≤ W ^ 18 := by omega
  have w643135 : W ≤ W ^ 18 := by simpa using mono (show 1 ≤ 18 by norm_num)
  have hY : 16 * m ^ 4 * W ^ 19 * W ^ 413 + 8 * m ^ 2 * (W ^ 247) ^ 2 + 8 * m ^ 3 ≤ 32 * W ^ 530 := by
    have a1 : 16 * m ^ 4 * W ^ 19 * W ^ 413 ≤ 16 * W ^ 530 :=
      calc _ ≤ 16 * (W ^ 18) ^ 4 * W ^ 19 * W ^ 413 := by gcongr
        _ = 16 * W ^ 504 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (mono (by norm_num))
    have a2 : 8 * m ^ 2 * (W ^ 247) ^ 2 ≤ 8 * W ^ 530 :=
      calc _ ≤ 8 * (W ^ 18) ^ 2 * (W ^ 247) ^ 2 := by gcongr
        _ = _ := by ring
    have a3 : 8 * m ^ 3 ≤ 8 * W ^ 530 :=
      calc _ ≤ 8 * (W ^ 18) ^ 3 := by gcongr
        _ = 8 * W ^ 54 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (mono (by norm_num))
    omega
  refine ⟨⟨W ^ 2, W ^ 5, W ^ 9, m, W ^ 15, W ^ 19, W ^ 45, W ^ 119, W ^ 247, W ^ 372, W ^ 413, W ^ 651, W ^ 513,
    hp _, hp _, by rw [← hm]; ring, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [← hm]; exact v791119 8 17 1 hW (le_of_eq (by ring)) (by norm_num)
  · have := hp 14
    have e : 64 * W ^ 5 * W ^ 9 = 64 * W ^ 14 := by ring
    exact v791119 65 14 1 hW (show _ + 1 ≤ _ by omega) (by norm_num)
  · exact v791119 7 18 1 hW (by omega) (by norm_num)
  · refine v791119 5760 43 2 hW ?_ (by norm_num)
    calc _ ≤ 5760 * (W ^ 18) ^ 2 * W ^ 5 * W ^ 2 := by gcongr
      _ = _ := by ring
  · refine v791119 3456 117 2 hW ?_ (by norm_num)
    calc _ ≤ 3456 * W ^ 45 * (W ^ 18) ^ 4 := by gcongr
      _ = _ := by ring
  · rw [← pow_mul]; exact v791119 4 493 1 hW (le_of_eq (by ring)) (by norm_num)
  · have := hp 371
    have e : 32 * W ^ 119 * W ^ 5 * W ^ 247 = 32 * W ^ 371 := by ring
    exact v791119 33 371 1 hW (show _ + 1 ≤ _ by omega) (by norm_num)
  · rw [← hm]; exact (v791119 2 18 1 hW le_rfl (by norm_num)).trans (mono (by norm_num))
  · refine v791119 2640 411 2 hW ?_ (by norm_num)
    calc _ ≤ 60 * (W ^ 18) ^ 3 * (44 * (W ^ 18) ^ 4 * (W ^ 19) ^ 2) * W ^ 247 := by gcongr
      _ = _ := by ring
  · refine v791119 393216 647 4 hW ?_ (by norm_num)
    calc _ ≤ 4096 * (W ^ 18) ^ 2 * W ^ 45 * (3 * (W ^ 18) ^ 2 * (32 * W ^ 530)) := by gcongr
      _ = _ := by ring
  · refine v791119 6 512 1 hW ?_ (by norm_num)
    have := hp 512
    have e : 4 * m * (W ^ 247) ^ 2 ≤ 4 * W ^ 512 :=
      calc _ ≤ 4 * W ^ 18 * (W ^ 247) ^ 2 := by gcongr
        _ = _ := by ring
    omega
  · refine v791119 2 669 1 hW ?_ (by norm_num)
    calc 2 * m * W ^ 651 ≤ 2 * W ^ 18 * W ^ 651 := by gcongr
      _ = _ := by ring

end w018216.v568754
