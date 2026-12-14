module

public import P.M22064

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w658809 {V Z : ℝ} {m : ℕ} {a b : ℤ} {S : Finset (ℤ × ℤ)}
    (hS : ∀ q : ℤ × ℤ, q ∈ S ↔ w160820 q.1 q.2 ≠ 0 ∧ ((|w160820 q.1 q.2| : ℤ) : ℝ) ≤ V ∧
      ((|q.1| ^ 3 : ℤ) : ℝ) ≤ Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m])
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ((S.filter fun q => 0 < σ * w160820 q.1 q.2 : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) =
      {q : ℤ × ℤ | q ∈ w866074 σ V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]} := by
  ext q
  have habs : 0 < σ * w160820 q.1 q.2 → |w160820 q.1 q.2| = σ * w160820 q.1 q.2 := by
    rcases hσ with rfl | rfl <;> intro h
    · rw [one_mul] at h ⊢; exact abs_of_pos h
    · rw [neg_one_mul] at h ⊢; exact abs_of_neg (neg_pos.mp h)
  simp only [Finset.coe_filter, hS, w866074, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨-, hV, w512847, ha, hb⟩, hpos⟩
    exact ⟨⟨hpos, habs hpos ▸ hV, w512847⟩, ha, hb⟩
  · rintro ⟨⟨hpos, hV, w512847⟩, ha, hb⟩
    refine ⟨⟨fun h => ?_, habs hpos ▸ hV, w512847, ha, hb⟩, hpos⟩
    rw [h, mul_zero] at hpos
    exact lt_irrefl 0 hpos

theorem w574960 : w283774 := by
  intro w997474 w035544 V Z hV w677867 w512847 m hm a b S hS
  have h1 := w035544 1 (Or.inl rfl)
  have h2 := w035544 (-1) (Or.inr rfl)
  have w934531 : 1 ≤ Z ^ ((1 : ℝ) / 3) := Real.one_le_rpow w512847 (by norm_num)
  have w201631 : 0 ≤ V ^ ((1 : ℝ) / 2) + V * Z ^ (-(1 : ℝ) / 6) := by positivity
  rcases lt_or_ge V 1 with hV1 | hV1
  · have hS0 : S = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun q hq => ?_
      obtain ⟨w713276, hle, -⟩ := (hS q).mp hq
      have : (1 : ℝ) ≤ ((|w160820 q.1 q.2| : ℤ) : ℝ) := by
        exact_mod_cast Int.one_le_abs w713276
      linarith
    have w304552 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hm)
    have w548602 : V ^ ((5 : ℝ) / 6) ≤ 1 := Real.rpow_le_one hV.le hV1.le (by norm_num)
    have w446516 : 0 ≤ w191135 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 := by
      unfold w191135; have := h1.2.1; have := h2.2.1; positivity
    have w137697 : w191135 * V ^ ((5 : ℝ) / 6) / (m : ℝ) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      unfold w191135
      nlinarith [h1.2.1, h1.2.2.1, h2.2.1, h2.2.2.1, Real.rpow_nonneg hV.le ((5 : ℝ) / 6)]
    rw [hS0, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg w446516]
    linarith
  · have hcard : (S.card : ℝ) =
        ({q : ℤ × ℤ | q ∈ w866074 1 V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard : ℕ) +
        ({q : ℤ × ℤ | q ∈ w866074 (-1) V Z ∧ q.1 ≡ a [ZMOD m] ∧ q.2 ≡ b [ZMOD m]}.ncard :
          ℕ) := by
      rw [← w658809 hS 1 (Or.inl rfl), ← w658809 hS (-1) (Or.inr rfl),
        Set.ncard_coe_finset, Set.ncard_coe_finset, ← Nat.cast_add]
      congr 1
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext q
        simp only [Finset.mem_union, Finset.mem_filter, one_mul, neg_one_mul, neg_pos]
        constructor
        · intro hq
          rcases lt_trichotomy (w160820 q.1 q.2) 0 with h | h | h
          · exact Or.inr ⟨hq, h⟩
          · exact absurd h ((hS q).mp hq).1
          · exact Or.inl ⟨hq, h⟩
        · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
      · rw [Finset.disjoint_filter]
        intro q _ h
        simp only [neg_one_mul, neg_pos, not_lt]
        exact (one_mul (w160820 q.1 q.2) ▸ h).le
    have e1 := w997474 1 (Or.inl rfl) V Z hV1 w677867 m hm a b
    have e2 := w997474 (-1) (Or.inr rfl) V Z hV1 w677867 m hm a b
    rw [hcard, w191135, add_mul, add_div]
    rw [abs_le] at e1 e2 ⊢
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

end w387988.w007212
