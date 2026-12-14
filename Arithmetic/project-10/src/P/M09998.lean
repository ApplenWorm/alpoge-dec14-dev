module

public import P.M22064

@[expose] public section

namespace w387988.w007212

open w387988.w304991 Finset

private theorem w971174 {q c x : ℤ} (hq : Prime q) {i j : ℕ}
    (hc : ¬q ^ (i + 1) ∣ c) (h : q ^ (i + j) ∣ c * x) : q ^ j ∣ x := by
  rw [← emultiplicity_lt_iff_not_dvd] at hc
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity q c = d at hc h
  generalize emultiplicity q x = e at h ⊢
  induction d using ENat.recTopCoe with
  | top => exact absurd hc not_top_lt
  | coe d =>
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe e => norm_cast at hc h ⊢; omega

private theorem w572727 {p : ℕ} (hp : p = 2 ∨ p = 3) {A B : ℤ}
    (w418967 : w448887 p A B) (hD : (p : ℤ) ^ 12 ∣ w160820 A B) : ¬(p : ℤ) ^ 6 ∣ B := by
  intro hB
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  refine w418967 ⟨?_, hB⟩
  have w347809 : (p : ℤ) ^ 12 ∣ 27 * B ^ 2 :=
    Dvd.dvd.mul_left (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hB 2) 27
  have w427030 : (p : ℤ) ^ (2 + 10) ∣ 4 * A ^ 3 := by
    rw [show 4 * A ^ 3 = w160820 A B - 27 * B ^ 2 by unfold w160820; ring]
    exact dvd_sub hD w347809
  have w754179 := w971174 hq (by rcases hp with rfl | rfl <;> norm_num) w427030
  rw [pow_three] at w754179
  by_contra hA
  have h7 := w971174 (i := 3) (j := 7) hq hA w754179
  exact hA (w971174 (i := 3) hq hA h7)

private theorem w856765 {p k : ℕ} (hp : p = 2 ∨ p = 3) (hk : 12 ≤ k)
    {A B B' : ℤ} (w418967 : w448887 p A B) (hD : (p : ℤ) ^ k ∣ w160820 A B)
    (hD' : (p : ℤ) ^ k ∣ w160820 A B') :
    (p : ℤ) ^ (k - 9) ∣ B - B' ∨ (p : ℤ) ^ (k - 9) ∣ B + B' := by
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  have hB := w572727 hp w418967 ((pow_dvd_pow _ hk).trans hD)
  have hX : (p : ℤ) ^ (3 + (6 + (k - 9))) ∣ 27 * ((B - B') * (B + B')) := by
    rw [show 3 + (6 + (k - 9)) = k by omega,
      show 27 * ((B - B') * (B + B')) = w160820 A B - w160820 A B' by unfold w160820; ring]
    exact dvd_sub hD hD'
  have hX' := w971174 hq (by rcases hp with rfl | rfl <;> norm_num) hX
  by_cases h7 : (p : ℤ) ^ 7 ∣ B - B'
  · have w382981 : ¬(p : ℤ) ^ 7 ∣ B + B' := fun w382981 ↦ hB <|
      w971174 (i := 1) hq (by rcases hp with rfl | rfl <;> norm_num) <|
        show (p : ℤ) ^ (1 + 6) ∣ 2 * B by
          rw [show 2 * B = (B - B') + (B + B') by ring]; exact dvd_add h7 w382981
    exact Or.inl (w971174 hq w382981 (by rwa [mul_comm] at hX'))
  · exact Or.inr (w971174 hq h7 hX')

open Classical in
private theorem w208990 {p k M : ℕ} (hp : p = 2 ∨ p = 3) (w433931 : k ≤ M) (A : ℤ) :
    #{b ∈ range (p ^ M) | w448887 p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ w160820 A (b : ℕ)} * p ^ k ≤
      p ^ 12 * p ^ M := by
  set s := {b ∈ range (p ^ M) | w448887 p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ w160820 A (b : ℕ)}
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  rcases le_total k 12 with hk | hk
  · rw [mul_comm (p ^ 12)]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hp1 hk)
    exact (card_filter_le _ _).trans (card_range _).le
  rcases s.eq_empty_or_nonempty with hs | ⟨b₀, hb₀⟩
  · simp [hs]
  have w432422 := (mem_filter.1 hb₀).2
  set n := p ^ (k - 9)
  have hn : 0 < n := by positivity
  have w205491 : ∀ b ∈ s, (b : ℤ) ≡ b₀ [ZMOD n] ∨ (b : ℤ) ≡ -b₀ [ZMOD n] := by
    intro b hb
    rcases w856765 hp hk w432422.1 w432422.2 (mem_filter.1 hb).2.2 with h | h
    · exact Or.inl (Int.modEq_iff_dvd.2 (by push_cast [n]; exact h))
    · refine Or.inr (Int.modEq_iff_dvd.2 ?_)
      rw [show -(b₀ : ℤ) - b = -(b₀ + b) by ring, dvd_neg]
      push_cast [n]; exact h
  have hcard : #s ≤ #(range (p ^ (M - (k - 9))) ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun b ↦ (b / n, decide ((b : ℤ) ≡ b₀ [ZMOD n]))) ?_ ?_
    · intro b hb
      simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
        and_true]
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_add, show M - (k - 9) + (k - 9) = M by omega]
      exact mem_range.1 (mem_filter.1 hb).1
    · intro b hb b' hb' hbb'
      simp only [Prod.mk.injEq, decide_eq_decide] at hbb'
      have w245098 : (b : ℤ) ≡ b' [ZMOD n] := by
        rcases w205491 b hb with h | h
        · exact h.trans (hbb'.2.1 h).symm
        · rcases w205491 b' hb' with h' | h'
          · exact (hbb'.2.2 h').trans h'.symm
          · exact h.trans h'.symm
      have w768060 : b % n = b' % n := Int.natCast_modEq_iff.1 w245098
      calc b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
        _ = n * (b' / n) + b' % n := by rw [hbb'.1, w768060]
        _ = b' := Nat.div_add_mod b' n
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at hcard
  calc #s * p ^ k ≤ p ^ (M - (k - 9)) * 2 * p ^ k := Nat.mul_le_mul_right _ hcard
    _ = 2 * p ^ (M - (k - 9) + k) := by ring
    _ = 2 * p ^ (M + 9) := by rw [show M - (k - 9) + k = M + 9 by omega]
    _ ≤ p ^ 3 * p ^ (M + 9) := Nat.mul_le_mul_right _ (by rcases hp with rfl | rfl <;> norm_num)
    _ = p ^ 12 * p ^ M := by ring

theorem w217441 : w500745 := by
  intro p hp k M w433931
  classical
  have hp0 : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have h := sum_le_sum fun a (_ : a ∈ range (p ^ M)) ↦ w208990 hp w433931 (a : ℤ)
  rw [← sum_mul, sum_const, card_range, smul_eq_mul] at h
  have w908846 : ∀ a : ℕ, ∑ b ∈ range (p ^ M),
      w869347 (w448887 p a b ∧ (p : ℤ) ^ k ∣ w160820 a b) =
        #{b ∈ range (p ^ M) | w448887 p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ w160820 a (b : ℕ)} := by
    intro a
    rw [natCast_card_filter]
    exact sum_congr rfl fun b _ ↦ by unfold w869347; split_ifs <;> rfl
  have w729626 : (0 : ℝ) < ((p ^ M : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact pow_pos hp0 M
  simp only [w483467, w908846]
  rw [div_le_div_iff₀ (pow_pos w729626 2) (pow_pos hp0 k)]
  have h' : ((∑ a ∈ range (p ^ M), #{b ∈ range (p ^ M) |
      w448887 p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ w160820 a (b : ℕ)} : ℕ) : ℝ) * (p : ℝ) ^ k ≤
        (p : ℝ) ^ 12 * ((p ^ M : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h.trans_eq (by ring)
  push_cast at h' ⊢
  exact h'

end w387988.w007212
