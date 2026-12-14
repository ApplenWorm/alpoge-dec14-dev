module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580.Field.v690086.w993584

open Classical in
def w999526 (P : ℕ) (x : ℝ) : ℕ := if h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k then Nat.find h else 0

def w263051 (P : ℕ) (x : ℝ) : ℕ := P ^ w999526 P x

def w202426 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := w263051 P x ^ (n + 3)

def w459440 (P : ℕ) (x : ℝ) (n q j : ℕ) : ℕ := w202426 P x n * (q / (w202426 P x n * w263051 P x ^ j))

def w697616 (P : ℕ) (x : ℝ) (n : ℕ) : ℕ := w202426 P x n * w263051 P x

theorem w933451 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) :
    x ≤ w263051 P x ∧ (w263051 P x : ℝ) < P * x ∧ P ∣ w263051 P x := by
  have hP1 : (1 : ℝ) < P := by exact_mod_cast (show 1 < P by omega)
  have h : ∃ k : ℕ, x ≤ (P : ℝ) ^ k := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt x hP1
    exact ⟨n, hn.le⟩
  have key : x ≤ (P : ℝ) ^ w999526 P x ∧ 0 < w999526 P x ∧
      (P : ℝ) ^ (w999526 P x - 1) < x := by
    unfold w999526
    simp only [h, ↓reduceDIte]
    have hpos : 0 < Nat.find h := (Nat.find_pos h).2 (by rw [pow_zero]; exact not_le.2 hx)
    exact ⟨Nat.find_spec h, hpos, not_le.1 (Nat.find_min h (Nat.sub_lt hpos one_pos))⟩
  obtain ⟨h1, hpos, h3⟩ := key
  unfold w263051
  refine ⟨by push_cast; exact h1, ?_, dvd_pow_self P hpos.ne'⟩
  push_cast
  rw [← Nat.sub_add_cancel (show 1 ≤ w999526 P x by omega), pow_succ']
  exact mul_lt_mul_of_pos_left h3 (by positivity)

private theorem w499275 (P : ℕ) (x : ℝ) : 0 < w263051 P x := by
  rcases Nat.eq_zero_or_pos P with rfl | hP
  · have h0 : w999526 0 x = 0 := by
      unfold w999526
      split_ifs with h
      · rw [Nat.find_eq_zero]
        obtain ⟨k, hk⟩ := h
        rw [pow_zero]
        refine hk.trans ?_
        rcases k with _ | k
        · simp
        · simp
      · rfl
    simp [w263051, h0]
  · unfold w263051
    exact pow_pos hP _

theorem w431064 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    w202426 P x n ∣ w459440 P x n q j ∧ w202426 P x n ∣ w697616 P x n ∧ w263051 P x ∣ w202426 P x n := by
  unfold w459440 w697616 w202426
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_pow_self _ (by omega)⟩

theorem w041712 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    w459440 P x n q j * w263051 P x ^ j ≤ q ∧
      (q : ℝ) - w202426 P x n * w263051 P x ^ j ≤ w459440 P x n q j * w263051 P x ^ j := by
  have hΓ := w499275 P x
  have hs : 0 < w202426 P x n := by unfold w202426; exact pow_pos hΓ _
  have hsG : 0 < w202426 P x n * w263051 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have e : w459440 P x n q j * w263051 P x ^ j
      = q / (w202426 P x n * w263051 P x ^ j) * (w202426 P x n * w263051 P x ^ j) := by
    unfold w459440; ring
  refine ⟨by rw [e]; exact Nat.div_mul_le_self _ _, ?_⟩
  have h3 : q < w459440 P x n q j * w263051 P x ^ j + w202426 P x n * w263051 P x ^ j := by
    rw [e]; exact Nat.lt_div_mul_add hsG
  have h4 : (q : ℝ) < (w459440 P x n q j : ℝ) * (w263051 P x : ℝ) ^ j
      + (w202426 P x n : ℝ) * (w263051 P x : ℝ) ^ j := by exact_mod_cast h3
  linarith

theorem w093492 (P : ℕ) (x : ℝ) (n q j : ℕ) :
    w459440 P x n q (j + 1) * w263051 P x ≤ w459440 P x n q j := by
  unfold w459440
  rw [pow_succ, ← mul_assoc (w202426 P x n),
    ← Nat.div_div_eq_div_mul q (w202426 P x n * w263051 P x ^ j) (w263051 P x),
    mul_assoc (w202426 P x n)]
  exact Nat.mul_le_mul le_rfl (Nat.div_mul_le_self _ _)

theorem w287337 {P : ℕ} (hP : 2 ≤ P) {x : ℝ} (hx : 1 < x) (n q j : ℕ)
    (hq : w202426 P x n * w263051 P x ^ j ≤ q) : w202426 P x n ≤ w459440 P x n q j ∧ 0 < w459440 P x n q j := by
  have hΓ := w499275 P x
  have hs : 0 < w202426 P x n := by unfold w202426; exact pow_pos hΓ _
  have hsG : 0 < w202426 P x n * w263051 P x ^ j := Nat.mul_pos hs (pow_pos hΓ _)
  have ht : 0 < q / (w202426 P x n * w263051 P x ^ j) := Nat.div_pos hq hsG
  unfold w459440
  exact ⟨le_mul_of_one_le_right (Nat.zero_le _) ht, Nat.mul_pos hs ht⟩

end w883580.Field.v690086.w993584
