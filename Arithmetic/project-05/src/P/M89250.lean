module
public import P.M65462

public section

namespace w439130.w409989.w451509

open Finset

private lemma w982503 (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ) {s : ℕ} (hs : s ∉ D) :
    ∏ d ∈ insert s D, (y + t d) - y ^ (insert s D).card -
        (∑ d ∈ insert s D, t d) * y ^ ((insert s D).card - 1) =
      (y + t s) * (∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)) +
        t s * (∑ d ∈ D, t d) * y ^ (D.card - 1) := by
  rw [prod_insert hs, sum_insert hs, card_insert_of_notMem hs]
  rcases Nat.eq_zero_or_pos D.card with h | h
  · rw [card_eq_zero.mp h]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, Nat.add_sub_cancel]
    ring

private lemma w835151 (D : Finset ℕ) (t : ℕ → ℤ) (y : ℤ) (s : ℕ) :
    y ^ 2 * |t s * (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      |t s| * (∑ d ∈ D, |t d|) * |y| ^ (D.card + 1) := by
  have hsum : |∑ d ∈ D, t d| ≤ ∑ d ∈ D, |t d| := abs_sum_le_sum_abs _ _
  rcases Nat.eq_zero_or_pos D.card with h | h
  · rw [card_eq_zero.mp h]
    simp
  · obtain ⟨k, hk⟩ : ∃ k, D.card = k + 1 := ⟨D.card - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, abs_mul, abs_mul, abs_pow]
    have hy : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [hy]
    have h1 : 0 ≤ |t s| := abs_nonneg _
    have h2 : 0 ≤ |y| ^ k := pow_nonneg (abs_nonneg _) _
    calc |y| ^ 2 * (|t s| * |∑ d ∈ D, t d| * |y| ^ k)
        = |t s| * |∑ d ∈ D, t d| * |y| ^ (k + 1 + 1) := by ring
      _ ≤ |t s| * (∑ d ∈ D, |t d|) * |y| ^ (k + 1 + 1) := by gcongr

private lemma w063642 (t : ℕ → ℤ) (y : ℤ) (hy : 1 ≤ |y|) (D : Finset ℕ) :
    y ^ 2 * |∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)| ≤
      (∏ d ∈ D, (1 + |t d|) - 1 - ∑ d ∈ D, |t d|) * |y| ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert s D hs ih =>
    rw [w982503 D t y hs, prod_insert hs, sum_insert hs, card_insert_of_notMem hs]
    set F := ∏ d ∈ D, (y + t d) - y ^ D.card - (∑ d ∈ D, t d) * y ^ (D.card - 1)
    set X := t s * (∑ d ∈ D, t d) * y ^ (D.card - 1)
    set P := ∏ d ∈ D, (1 + |t d|)
    set S := ∑ d ∈ D, |t d|
    have hE := w835151 D t y s
    have hA : 0 ≤ |y| := abs_nonneg y
    have hT : 0 ≤ |t s| := abs_nonneg _
    have w462571 : 0 < |y| ^ D.card := pow_pos (by linarith) _
    have hsq : 0 ≤ y ^ 2 := sq_nonneg y
    have hG : 0 ≤ P - 1 - S := by
      by_contra hneg
      have : (P - 1 - S) * |y| ^ D.card < 0 := mul_neg_of_neg_of_pos (by linarith) w462571
      have : 0 ≤ y ^ 2 * |F| := mul_nonneg hsq (abs_nonneg _)
      linarith
    have w500833 : |y + t s| ≤ |y| * (1 + |t s|) := by
      have := abs_add_le y (t s)
      nlinarith
    have hF : 0 ≤ |F| := abs_nonneg F
    calc y ^ 2 * |(y + t s) * F + X|
        ≤ |y + t s| * (y ^ 2 * |F|) + y ^ 2 * |X| := by
          have := abs_add_le ((y + t s) * F) X
          rw [abs_mul] at this
          nlinarith
      _ ≤ (|y| * (1 + |t s|)) * ((P - 1 - S) * |y| ^ D.card) + |t s| * S * |y| ^ (D.card + 1) := by
          gcongr
      _ = ((1 + |t s|) * P - 1 - (|t s| + S)) * |y| ^ (D.card + 1) := by ring

theorem w259968 : w056118 := by
  intro D t y
  have hP : 0 ≤ ∏ d ∈ D, (1 + |t d|) := prod_nonneg fun d _ => by positivity
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    positivity
  · have h1 : 1 ≤ |y| := Int.one_le_abs hy
    have hS : 0 ≤ ∑ d ∈ D, |t d| := sum_nonneg fun d _ => abs_nonneg _
    have w462571 : 0 ≤ |y| ^ D.card := pow_nonneg (abs_nonneg _) _
    calc _ ≤ (∏ d ∈ D, (1 + |t d|) - 1 - ∑ d ∈ D, |t d|) * |y| ^ D.card :=
          w063642 t y h1 D
      _ ≤ (∏ d ∈ D, (1 + |t d|)) * |y| ^ D.card := by gcongr; linarith

end w439130.w409989.w451509
