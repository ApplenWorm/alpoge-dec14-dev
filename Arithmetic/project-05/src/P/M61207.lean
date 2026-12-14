module
public import P.M18343

@[expose] public section

namespace w387988

private lemma w761597 {k h t : ℕ} (hk : 2 ≤ k) (s : Finset ℕ) (r : ℕ → ℕ)
    (hr : ∀ i ∈ s, 0 < r i) (hhk : h ≤ k) (hP : ∏ i ∈ s, r i ≤ h ^ h * 4 ^ k)
    (ht : 2 ^ (10 * k) ≤ k ^ t) :
    6 * (s.filter (fun i => ¬ r i ^ 5 ≤ k ^ 6)).card ≤ 5 * h + t := by
  set B := s.filter (fun i => ¬ r i ^ 5 ≤ k ^ 6) with hB
  have h1 : (k ^ 6) ^ B.card ≤ ∏ i ∈ B, r i ^ 5 :=
    Finset.pow_card_le_prod _ _ _ fun i hi => le_of_lt (not_le.mp (Finset.mem_filter.1 hi).2)
  have h3 : ∏ i ∈ B, r i ≤ ∏ i ∈ s, r i := by
    rw [← Finset.prod_filter_mul_prod_filter_not s (fun i => r i ^ 5 ≤ k ^ 6)]
    exact Nat.le_mul_of_pos_left _ (Finset.prod_pos fun i hi => hr i (Finset.mem_filter.1 hi).1)
  have e : (4 : ℕ) ^ k = 2 ^ (2 * k) := by rw [pow_mul]; norm_num
  have h4 : (∏ i ∈ s, r i) ^ 5 ≤ k ^ (5 * h) * k ^ t :=
    calc (∏ i ∈ s, r i) ^ 5 ≤ (h ^ h * 4 ^ k) ^ 5 := Nat.pow_le_pow_left hP 5
      _ = h ^ (5 * h) * 2 ^ (10 * k) := by rw [e]; ring
      _ ≤ k ^ (5 * h) * k ^ t := Nat.mul_le_mul (Nat.pow_le_pow_left hhk _) ht
  have h5 : k ^ (6 * B.card) ≤ k ^ (5 * h + t) := by
    calc k ^ (6 * B.card) = (k ^ 6) ^ B.card := pow_mul _ _ _
      _ ≤ ∏ i ∈ B, r i ^ 5 := h1
      _ = (∏ i ∈ B, r i) ^ 5 := Finset.prod_pow _ _ _
      _ ≤ (∏ i ∈ s, r i) ^ 5 := Nat.pow_le_pow_left h3 5
      _ ≤ k ^ (5 * h) * k ^ t := h4
      _ = k ^ (5 * h + t) := (pow_add _ _ _).symm
  exact (Nat.pow_le_pow_iff_right hk).1 h5

theorem w617630 : ∃ K : ℕ, ∀ k ≥ K, ∀ (s : Finset ℕ) (r : ℕ → ℕ), s.card = k / 2 →
    (∀ i ∈ s, 0 < r i) → ∏ i ∈ s, r i ≤ (k / 2) ^ (k / 2) * 4 ^ k →
      29 * (k / 1200 + 1) < (s.filter (fun i => r i ^ 5 ≤ k ^ 6)).card := by
  refine ⟨2 ^ 100, fun k hk s r hs hr hP => ?_⟩
  have w053627 : 2 ≤ k := le_trans (by norm_num) hk
  have w809222 : 10000 ≤ k := le_trans (by norm_num) hk
  have ht : 2 ^ (10 * k) ≤ k ^ (k / 10 + 1) :=
    calc 2 ^ (10 * k) ≤ 2 ^ (100 * (k / 10 + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (2 ^ 100) ^ (k / 10 + 1) := pow_mul _ _ _
      _ ≤ k ^ (k / 10 + 1) := Nat.pow_le_pow_left hk _
  have hB := w761597 w053627 s r hr (Nat.div_le_self k 2) hP ht
  have hc := Finset.card_filter_add_card_filter_not (s := s) (fun i => r i ^ 5 ≤ k ^ 6)
  omega

end w387988
