import P.M48284

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem w241915 [CharZero F] {c : Fin 4 → F} (w713276 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w495259 : ∀ i j, i ≠ j → v132842 D c i j ≠ 0) (hR : w376741.w022940 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (w242643 : v (c j) = max (v (c 2)) (v (c 3))) :
    (∀ l, v (c l) * v (v132842 D c 0 1) < v (c i) * w965545 D v c) ∧
      v (c i) * v (v132842 D c 2 3) < v (c j) * w965545 D v c := by
  set E := w965545 D v c with w730890
  set N := n746359 v c with w902749
  have w573381 : ∀ k, v (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).2 (w713276 k)
  have hle := w397330 v c
  have hN : N ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (w573381 0)) (hle 0))
  have w595136 : (0 : Γ) < N := zero_lt_iff.2 hN
  have hE : E ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff v).2 (w495259 0 1 (by decide))))
    (w977880 D v c 0 1))
  have w127206 : N = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := w874138 v c
  have e2 : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -e
  have U : (∀ l, v (c l) * v (v132842 D c 0 1) < v (c i) * E) ∧ v (c i) * v (v132842 D c 2 3) < v (c j) * E ∧
      v (v132842 D c 0 1) < E ∧ v (v132842 D c 2 3) < E := by
    unfold w376741.w022940 at hR
    split_ifs at hR with hem
    · have w912459 : max (v (c 0)) (v (c 1)) < N := (div_lt_one₀ w595136).1 (by simpa [w376741.e721402] using hem)
      have w676891 : max (v (c 2)) (v (c 3)) = N := by
        rw [w127206] at w912459 ⊢
        rcases max_choice (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) with h | h
        · rw [h] at w912459; exact absurd w912459 (lt_irrefl _)
        · rw [h]
      have hbe : v (c 2 ^ 8 - c 3 ^ 8) < N ^ 8 := by
        rw [e2]
        refine lt_of_le_of_lt (v.map_sub _ _) (max_lt ?_ ?_) <;> rw [map_pow] <;>
          exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) w912459) zero_le (by norm_num)
      obtain ⟨p2, w042049⟩ := w046682 v hN w676891 hbe
      have hp := hR.1
      simp only [w376741.w153357, w376741.e721402, f670928, ← w730890, ← w902749] at hp
      have hp' : v (v132842 D c 0 1) < max (v (c 0)) (v (c 1)) / N * E := by
        have := (div_lt_iff₀ (pow_pos w595136 2)).1 hp
        rw [mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hN)] at this
        exact this
      have w194011 : N * (max (v (c 0)) (v (c 1)) / N * E) = max (v (c 0)) (v (c 1)) * E := by
        rw [div_eq_mul_inv]
        calc N * (max (v (c 0)) (v (c 1)) * N⁻¹ * E) = (N * N⁻¹) * (max (v (c 0)) (v (c 1)) * E) := by ac_rfl
          _ = _ := by rw [mul_inv_cancel₀ hN, one_mul]
      have w550909 : v (v132842 D c 0 1) < E := lt_of_lt_of_le hp'
        (mul_le_of_le_one_left zero_le ((div_le_one₀ w595136).2 w912459.le))
      have h23 : N ^ 7 * v (v132842 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := by
        have hq := congrArg v (w703784 D c e)
        rw [map_mul, map_pow, p2] at hq
        rw [hq]
        refine (v.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul, map_pow] <;>
          exact mul_le_mul' (pow_le_pow_left₀ zero_le (by simp) 7) (w977880 D v c _ _)
      have w376869 : max (v (c 0)) (v (c 1)) ^ 8 * E < N ^ 8 * E :=
        mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w912459 zero_le (by norm_num)) (zero_lt_iff.2 hE)
      refine ⟨fun l => ?_, ?_, w550909, ?_⟩
      · rw [hmi]
        calc v (c l) * v (v132842 D c 0 1) ≤ N * v (v132842 D c 0 1) := mul_le_mul_of_nonneg_right (hle l) zero_le
          _ < N * (max (v (c 0)) (v (c 1)) / N * E) := w078567 hN hp'
          _ = _ := w194011
      · rw [hmi, w242643, w676891]
        apply w946014 (a := N ^ 7)
        calc N ^ 7 * (max (v (c 0)) (v (c 1)) * v (v132842 D c 2 3))
            = max (v (c 0)) (v (c 1)) * (N ^ 7 * v (v132842 D c 2 3)) := mul_left_comm _ _ _
          _ ≤ max (v (c 0)) (v (c 1)) * (max (v (c 0)) (v (c 1)) ^ 7 * E) := w507036 h23
          _ = max (v (c 0)) (v (c 1)) ^ 8 * E := by rw [← mul_assoc, ← pow_succ']
          _ < N ^ 8 * E := w376869
          _ = N ^ 7 * (N * E) := by rw [pow_succ, mul_assoc]
      · apply w946014 (a := N ^ 7)
        calc N ^ 7 * v (v132842 D c 2 3) ≤ max (v (c 0)) (v (c 1)) ^ 7 * E := h23
          _ < N ^ 7 * E := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w912459 zero_le (by norm_num))
              (zero_lt_iff.2 hE)
    · obtain ⟨hac, hnb, hnn, -⟩ := hR
      have w628058 : max (v (c 0)) (v (c 1)) = N := le_antisymm (max_le (hle 0) (hle 1))
        ((one_le_div₀ w595136).1 (not_lt.1 (by simpa [w376741.e721402] using hem)))
      have hA := w857083 v c
      have w052495 : max (v (c 2)) (v (c 3)) = N := by
        have := hac
        simp only [w376741.e721402, hA] at this
        have h' := (div_eq_one_iff_eq hN).1 this
        simpa [w023256] using h'
      have hbe : v (c 0 ^ 8 - c 1 ^ 8) < N ^ 8 := by
        simp only [w376741.o097893, w376741.v641011] at hnb
        exact (div_lt_one₀ (pow_pos w595136 8)).1 hnb
      obtain ⟨p0, p1⟩ := w046682 v hN w628058 hbe
      obtain ⟨p2, w042049⟩ := w046682 v hN w052495 (by rw [e2]; exact hbe)
      simp only [o153732, f670928, ← w730890, ← w902749] at hnn
      have hlt := (div_lt_div_iff_of_pos_right (pow_pos w595136 2)).1 hnn
      have w627721 : v (v132842 D c 0 1) < E := lt_of_le_of_lt (le_max_left _ _) hlt
      have w131753 : v (v132842 D c 2 3) < E := lt_of_le_of_lt (le_max_right _ _) hlt
      have hci : v (c i) = N := by rw [hmi, w628058]
      have hcj : v (c j) = N := by rw [w242643, w052495]
      have w264725 : ∀ l, v (c l) = N := fun l => by fin_cases l <;> assumption
      refine ⟨fun l => ?_, ?_, w627721, w131753⟩
      · rw [w264725 l, hci]; exact w078567 hN w627721
      · rw [hci, hcj]; exact w078567 hN w131753
  exact ⟨U.1, U.2.1⟩

theorem w288824 (b : Fin 4 → F) (k l : Fin 4) :
    v132842 D (w023256 b) k l = v132842 D b (![2, 3, 0, 1] k) (![2, 3, 0, 1] l) := by
  fin_cases k <;> fin_cases l <;> rfl

theorem w959394 (b : Fin 4 → F) : w965545 D v (w023256 b) = w965545 D v b := by
  apply le_antisymm
  · obtain ⟨k, l, h⟩ := w121312 D v (w023256 b)
    rw [← h, w288824]; exact w977880 D v b _ _
  · obtain ⟨k, l, h⟩ := w121312 D v b
    rw [← h]
    have e : ∀ m : Fin 4, ![2, 3, 0, 1] (![2, 3, 0, 1] m) = m := fun m => by fin_cases m <;> rfl
    have := w977880 D v (w023256 b) (![2, 3, 0, 1] k) (![2, 3, 0, 1] l)
    rwa [w288824, e, e] at this

theorem w508950 [CharZero F] {b : Fin 4 → F} (s : w376741.w897359 D b) (side : Bool)
    (hR : w376741.w022940 D v δ (w376741.v992182 side b)) :
    (∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
      v (b j) = max (v (b 2)) (v (b 3)) → v (v132842 D b i j) = w965545 D v b) ∧
    max (v (b 2)) (v (b 3)) * v (v132842 D b 0 1) < max (v (b 0)) (v (b 1)) * w965545 D v b ∧
    max (v (b 0)) (v (b 1)) * v (v132842 D b 2 3) < max (v (b 2)) (v (b 3)) * w965545 D v b := by
  obtain ⟨e, w713276, -, w495259⟩ := s
  have w780557 : ∃ i, (i = 0 ∨ i = 1) ∧ v (b i) = max (v (b 0)) (v (b 1)) := by
    rcases max_choice (v (b 0)) (v (b 1)) with h | h
    · exact ⟨0, Or.inl rfl, h.symm⟩
    · exact ⟨1, Or.inr rfl, h.symm⟩
  have w100606 : ∃ j, (j = 2 ∨ j = 3) ∧ v (b j) = max (v (b 2)) (v (b 3)) := by
    rcases max_choice (v (b 2)) (v (b 3)) with h | h
    · exact ⟨2, Or.inl rfl, h.symm⟩
    · exact ⟨3, Or.inr rfl, h.symm⟩
  obtain ⟨i0, w802658, w163815⟩ := w780557
  obtain ⟨w271445, hj0, w124245⟩ := w100606
  cases side
  · have hs : w376741.v992182 false b = b := by simp [w376741.v992182]
    rw [hs] at hR
    obtain ⟨w383021, w851666⟩ := w241915 D v δ w713276 e w495259 hR w802658 hj0 w163815 w124245
    refine ⟨fun i j hi hj hmi w242643 => w653951 D v δ w713276 e w495259 hR hi hj hmi w242643, ?_, ?_⟩
    · have := w383021 w271445; rwa [w124245, w163815] at this
    · rwa [w163815, w124245] at w851666
  · have hs : w376741.v992182 true b = w023256 b := by simp [w376741.v992182]
    rw [hs] at hR
    have hne' : ∀ i, w023256 b i ≠ 0 := fun i => by fin_cases i <;> simp [w023256, w713276]
    have e' : w023256 b 0 ^ 8 + w023256 b 3 ^ 8 = w023256 b 1 ^ 8 + w023256 b 2 ^ 8 := by
      simp [w023256]; linear_combination -e
    have w525732 : ∀ i j, i ≠ j → v132842 D (w023256 b) i j ≠ 0 := fun i j hij => by
      rw [w288824]; apply w495259
      fin_cases i <;> fin_cases j <;> simp_all
    have w671926 : w023256 b 0 = b 2 := rfl
    have hA1 : w023256 b 1 = b 3 := rfl
    have hA2 : w023256 b 2 = b 0 := rfl
    have w427030 : w023256 b 3 = b 1 := rfl
    have tr : ∀ i j, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3) → v (b i) = max (v (b 0)) (v (b 1)) →
        v (b j) = max (v (b 2)) (v (b 3)) → v (v132842 D b i j) = w965545 D v b := by
      intro i j hi hj hmi w242643
      have key : ∀ i' j', (i' = 0 ∨ i' = 1) → (j' = 2 ∨ j' = 3) → w023256 b i' = b j → w023256 b j' = b i →
          v132842 D (w023256 b) i' j' = -v132842 D b i j := by
        intro i' j' hi' hj' h1 h2
        simp only [v132842, h1, h2]; ring
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      all_goals first
        | (have h := w653951 D v δ hne' e' w525732 hR (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
              (by simpa [w671926, hA1] using w242643) (by simpa [hA2, w427030] using hmi)
           rw [key 0 2 (Or.inl rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, w959394] at h; exact h)
        | (have h := w653951 D v δ hne' e' w525732 hR (i := 0) (j := 3) (Or.inl rfl) (Or.inr rfl)
              (by simpa [w671926, hA1] using w242643) (by simpa [hA2, w427030] using hmi)
           rw [key 0 3 (Or.inl rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, w959394] at h; exact h)
        | (have h := w653951 D v δ hne' e' w525732 hR (i := 1) (j := 2) (Or.inr rfl) (Or.inl rfl)
              (by simpa [w671926, hA1] using w242643) (by simpa [hA2, w427030] using hmi)
           rw [key 1 2 (Or.inr rfl) (Or.inl rfl) rfl rfl, Valuation.map_neg, w959394] at h; exact h)
        | (have h := w653951 D v δ hne' e' w525732 hR (i := 1) (j := 3) (Or.inr rfl) (Or.inr rfl)
              (by simpa [w671926, hA1] using w242643) (by simpa [hA2, w427030] using hmi)
           rw [key 1 3 (Or.inr rfl) (Or.inr rfl) rfl rfl, Valuation.map_neg, w959394] at h; exact h)
    refine ⟨tr, ?_, ?_⟩
    ·
      have w356344 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (w023256 b i') = max (v (w023256 b 0)) (v (w023256 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [w671926, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [w671926, hA1] using h.symm⟩
      have w369151 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (w023256 b j') = max (v (w023256 b 2)) (v (w023256 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, w427030] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, w427030] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := w356344
      obtain ⟨j', hj', h2⟩ := w369151
      have w851666 := (w241915 D v δ hne' e' w525732 hR hi' hj' h1 h2).2
      rw [h1, h2, w959394, w288824] at w851666
      simpa [w671926, hA1, hA2, w427030] using w851666
    · have w356344 : ∃ i', (i' = 0 ∨ i' = 1) ∧ v (w023256 b i') = max (v (w023256 b 0)) (v (w023256 b 1)) := by
        rcases max_choice (v (b 2)) (v (b 3)) with h | h
        · exact ⟨0, Or.inl rfl, by simpa [w671926, hA1] using h.symm⟩
        · exact ⟨1, Or.inr rfl, by simpa [w671926, hA1] using h.symm⟩
      have w369151 : ∃ j', (j' = 2 ∨ j' = 3) ∧ v (w023256 b j') = max (v (w023256 b 2)) (v (w023256 b 3)) := by
        rcases max_choice (v (b 0)) (v (b 1)) with h | h
        · exact ⟨2, Or.inl rfl, by simpa [hA2, w427030] using h.symm⟩
        · exact ⟨3, Or.inr rfl, by simpa [hA2, w427030] using h.symm⟩
      obtain ⟨i', hi', h1⟩ := w356344
      obtain ⟨j', hj', h2⟩ := w369151
      have w383021 := (w241915 D v δ hne' e' w525732 hR hi' hj' h1 h2).1 j'
      rw [h1, h2, w959394, w288824] at w383021
      simpa [w671926, hA1, hA2, w427030] using w383021

end
end w439130.w208215
