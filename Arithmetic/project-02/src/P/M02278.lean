import P.M38318

namespace w439130.w949381

theorem w063083 (M : ℕ) : w714063 0 M = 0 := rfl

theorem w445221 (l M : ℕ) : w714063 (l + 1) M = 2 * M + w714063 l (8 * (2 * M + 1) ^ 2) := rfl

theorem w299698 : ∀ (l M M' : ℕ), M ≤ M' → w714063 l M ≤ w714063 l M'
  | 0, M, M', _ => by simp [w063083]
  | l + 1, M, M', h => by
    rw [w445221, w445221]
    have h1 : 8 * (2 * M + 1) ^ 2 ≤ 8 * (2 * M' + 1) ^ 2 := by
      have : 2 * M + 1 ≤ 2 * M' + 1 := by omega
      have := Nat.pow_le_pow_left this 2
      omega
    have h2 := w299698 l _ _ h1
    omega

theorem w349565 (l M : ℕ) : w714063 l M ≤ w714063 (l + 1) M := by
  rw [w445221]
  have h1 : M ≤ 8 * (2 * M + 1) ^ 2 := by nlinarith
  have h2 := w299698 l _ _ h1
  omega

theorem w351762 (M l l' : ℕ) (h : l ≤ l') : w714063 l M ≤ w714063 l' M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (w349565 _ M)

theorem w797645 (a b : ℕ) : ∀ k : ℕ, 1 ≤ k → a ^ k + b ≤ (a + b) ^ k
  | 0, h => absurd h (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := w797645 a b (k + 1) (by omega)
    have e1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have e2 : (a + b) ^ (k + 2) = (a + b) ^ (k + 1) * (a + b) := pow_succ (a + b) (k + 1)
    have h3 : (a ^ (k + 1) + b) * (a + b) ≤ (a + b) ^ (k + 1) * (a + b) :=
      Nat.mul_le_mul_right _ ih
    have h4 : b ≤ b * b := Nat.le_mul_self b
    rw [e1, e2]
    nlinarith [Nat.zero_le (a ^ (k + 1) * b), Nat.zero_le (b * a)]

theorem w443754 (M : ℕ) : 8 * (8 * (2 * M + 1) ^ 2) + 8 + 2 * M ≤ (8 * M + 8) ^ 3 := by
  nlinarith [Nat.zero_le (M * M * M), Nat.zero_le (M * M), Nat.zero_le M]

theorem w698497 : ∀ (l M : ℕ), w714063 l M ≤ (8 * M + 8) ^ (3 ^ l)
  | 0, M => by simp [w063083]
  | l + 1, M => by
    rw [w445221]
    set X := 8 * (2 * M + 1) ^ 2 with hX
    have ih := w698497 l X
    have hk : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by norm_num)
    have h1 : (8 * X + 8) ^ (3 ^ l) + 2 * M ≤ (8 * X + 8 + 2 * M) ^ (3 ^ l) :=
      w797645 _ _ _ hk
    have h2 : (8 * X + 8 + 2 * M) ^ (3 ^ l) ≤ ((8 * M + 8) ^ 3) ^ (3 ^ l) :=
      Nat.pow_le_pow_left (by rw [hX]; exact w443754 M) _
    have h3 : ((8 * M + 8) ^ 3) ^ (3 ^ l) = (8 * M + 8) ^ (3 ^ (l + 1)) := by
      rw [← pow_mul, pow_succ 3 l, Nat.mul_comm (3 ^ l) 3]
    omega

theorem w258432 : w106873 := by
  refine ⟨fun l l' M M' hl hM => ?_, w698497⟩
  exact le_trans (w299698 l M M' hM) (w351762 M' l l' hl)

end w439130.w949381
