import P.M42059

namespace w439130.w611278

private theorem w914020 (n : ℕ) : 2 * ack 5 n ≤ ack 7 n := by
  have h : ack 2 (ack 5 n) < ack (max 2 5 + 2) n := ack_ack_lt_ack_max_add_two 2 5 n
  rw [ack_two] at h
  have : max 2 5 + 2 = 7 := rfl
  rw [this] at h
  omega

theorem w287805 : w121123 := by
  intro g
  have w469651 : w595962.w519040 g ≤ ack 5 (g + 5) := (w595962.w090769 le_rfl).1 g
  change 2 * w595962.w519040 g ≤ ack 10 (g + 5)
  calc 2 * w595962.w519040 g ≤ 2 * ack 5 (g + 5) := Nat.mul_le_mul_left 2 w469651
    _ ≤ ack 7 (g + 5) := w914020 _
    _ ≤ ack 10 (g + 5) := ack_mono_left _ (by decide)

end w439130.w611278
