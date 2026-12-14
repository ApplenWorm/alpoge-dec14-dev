import P.M87160

section

namespace w403962.v823908

private theorem w890265 {l M M' : ℕ} (hM : M ≤ M') :
    w439130.w949381.w714063 l M ≤ w439130.w949381.w714063 l M' := by
  induction l generalizing M M' with
  | zero => exact le_rfl
  | succ l ih => exact add_le_add (by omega) (ih (by gcongr))

private theorem w699373 (M : ℕ) : Monotone fun l => w439130.w949381.w714063 l M :=
  monotone_nat_of_le_succ fun l =>
    (w890265 (by nlinarith)).trans (Nat.le_add_left _ (2 * M))

theorem w800007 {l l' M M' : ℕ} (hl : l ≤ l') (hM : M ≤ M') :
    w439130.w949381.w714063 l M ≤ w439130.w949381.w714063 l' M' :=
  (w890265 hM).trans (w699373 M' hl)

theorem w544808 (l M : ℕ) : w439130.w949381.w714063 l M ≤ (8 * M + 8) ^ (3 ^ l) := by
  induction l generalizing M with
  | zero => exact Nat.zero_le _
  | succ l ih =>
    have hk : 3 ^ l ≠ 0 := by positivity
    calc w439130.w949381.w714063 (l + 1) M = 2 * M + w439130.w949381.w714063 l (8 * (2 * M + 1) ^ 2) := rfl
      _ ≤ (2 * M) ^ 3 ^ l + (8 * (8 * (2 * M + 1) ^ 2) + 8) ^ 3 ^ l :=
        add_le_add (Nat.le_self_pow hk _) (ih _)
      _ ≤ (2 * M + (8 * (8 * (2 * M + 1) ^ 2) + 8)) ^ 3 ^ l :=
        pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hk
      _ ≤ ((8 * M + 8) ^ 3) ^ 3 ^ l := by gcongr; nlinarith
      _ = (8 * M + 8) ^ 3 ^ (l + 1) := by rw [pow_succ' 3 l, pow_mul]

end w403962.v823908
