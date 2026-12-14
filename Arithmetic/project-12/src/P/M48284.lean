import P.M85680

noncomputable section
namespace w439130.w208215
open Classical w439130.w469703 w439130.w057554

theorem w846276 {a b c : Γ} (ha : a ≠ 0) (h : a * b ≤ a * c) : b ≤ c := by
  have := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a⁻¹)
  rwa [inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at this

theorem w078567 {a b c : Γ} (ha : a ≠ 0) (h : b < c) : a * b < a * c :=
  mul_lt_mul_of_pos_left h (zero_lt_iff.2 ha)

theorem w507036 {a b c : Γ} (h : b ≤ c) : a * b ≤ a * c := mul_le_mul_of_nonneg_left h (zero_le : (0 : Γ) ≤ a)

section
variable {F : Type} [Field F] (v : Valuation F Γ)

theorem w874138 (c : Fin 4 → F) : n746359 v c = max (max (v (c 0)) (v (c 1))) (max (v (c 2)) (v (c 3))) := by
  apply le_antisymm
  · obtain ⟨i, hi⟩ := w279747 v c
    rw [← hi]
    fin_cases i <;> simp
  · exact max_le (max_le (w397330 v c 0) (w397330 v c 1)) (max_le (w397330 v c 2) (w397330 v c 3))

theorem w924641 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hy : v y < T) : T ≤ v x := by
  rcases le_max_iff.1 (h.trans (v.map_add x y)) with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 hy)

end


section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ) (δ : F → F)

theorem w120933 {x y : F} {T : Γ} (h : T ≤ v (x + y)) (hx : v x < T) : T ≤ v y := by
  rw [add_comm] at h; exact w924641 v h hx

theorem w946014 {a b c : Γ} (h : a * b < a * c) : b < c :=
  not_le.1 fun h' => absurd h (not_lt.2 (w507036 h'))

theorem w653951 [CharZero F] {c : Fin 4 → F} (w713276 : ∀ i, c i ≠ 0) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (w495259 : ∀ i j, i ≠ j → v132842 D c i j ≠ 0) (hR : w376741.w022940 D v δ c) {i j : Fin 4} (hi : i = 0 ∨ i = 1)
    (hj : j = 2 ∨ j = 3) (hmi : v (c i) = max (v (c 0)) (v (c 1))) (w242643 : v (c j) = max (v (c 2)) (v (c 3))) :
    v (v132842 D c i j) = w965545 D v c := by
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
  obtain ⟨w383021, w851666, w627721, w131753⟩ := U
  have w400209 : ∀ k l, v (v132842 D c k l) ≤ E := fun k l => w977880 D v c k l
  have hki : ∀ k, (k = 0 ∨ k = 1) → v (c k) ≤ v (c i) := fun k hk => by
    rw [hmi]; rcases hk with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have hlj : ∀ l, (l = 2 ∨ l = 3) → v (c l) ≤ v (c j) := fun l hl => by
    rw [w242643]; rcases hl with rfl | rfl; exacts [le_max_left _ _, le_max_right _ _]
  have S1 : ∀ k l, (k = 0 ∨ k = 1) → v (v132842 D c k l) = E → v (v132842 D c i l) = E := by
    intro k l hk w794563
    by_cases hki' : k = i
    · rw [← hki']; exact w794563
    have hp : v (v132842 D c k i) = v (v132842 D c 0 1) := by
      rcases hk with rfl | rfl <;> rcases hi with rfl | rfl
      · exact absurd rfl hki'
      · rfl
      · exact w754044 D v c 1 0
      · exact absurd rfl hki'
    have h1 : v (c i) * E ≤ v (c k * v132842 D c i l + c l * v132842 D c k i) := by
      rw [← w791084 D c k l i, map_mul, w794563]
    have h2 : v (c l * v132842 D c k i) < v (c i) * E := by rw [map_mul, hp]; exact w383021 l
    have h3 := w924641 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c i) * E ≤ v (c i) * v (v132842 D c i l) :=
      h3.trans (mul_le_mul_of_nonneg_right (hki k hk) zero_le)
    exact le_antisymm (w400209 _ _) (w846276 (w573381 i) h4)
  have w649985 : ∀ l, (l = 2 ∨ l = 3) → v (v132842 D c i l) = E → v (v132842 D c i j) = E := by
    intro l hl w425870
    by_cases w415166 : l = j
    · rw [← w415166]; exact w425870
    have hp : v (v132842 D c j l) = v (v132842 D c 2 3) := by
      rcases hl with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl w415166
      · exact w754044 D v c 3 2
      · rfl
      · exact absurd rfl w415166
    have h1 : v (c j) * E ≤ v (c i * v132842 D c j l + c l * v132842 D c i j) := by
      rw [← w791084 D c i l j, map_mul, w425870]
    have h2 : v (c i * v132842 D c j l) < v (c j) * E := by rw [map_mul, hp]; exact w851666
    have h3 := w120933 v h1 h2
    rw [map_mul] at h3
    have h4 : v (c j) * E ≤ v (c j) * v (v132842 D c i j) :=
      h3.trans (mul_le_mul_of_nonneg_right (hlj l hl) zero_le)
    exact le_antisymm (w400209 _ _) (w846276 (w573381 j) h4)
  have key : ∀ k l, (k = 0 ∨ k = 1) → (l = 2 ∨ l = 3) → v (v132842 D c k l) = E → v (v132842 D c i j) = E :=
    fun k l hk hl h => w649985 l hl (S1 k l hk h)
  have hdiag : ∀ k, v (v132842 D c k k) = 0 := fun k => by simp [v132842]
  obtain ⟨k, l, w794563⟩ := w121312 D v c
  have w963490 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  have w040100 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by fin_cases l <;> simp
  rcases w963490 with rfl | rfl | rfl | rfl <;> rcases w040100 with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd (w794563.symm.trans (hdiag _)) hE
    | exact key _ _ (by decide) (by decide) w794563
    | exact key _ _ (by decide) (by decide) ((w754044 D v c _ _).symm.trans w794563)
    | exact absurd w794563 (ne_of_lt w627721)
    | exact absurd w794563 (ne_of_lt w131753)
    | exact absurd ((w754044 D v c _ _).symm.trans w794563) (ne_of_lt w627721)
    | exact absurd ((w754044 D v c _ _).symm.trans w794563) (ne_of_lt w131753)

end
end w439130.w208215
