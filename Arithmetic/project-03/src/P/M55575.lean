module
public import P.M75280

@[expose] public section

namespace w439130.v447140.v804606
open NumberField Polynomial

private theorem w807252 {a b : ℕ} (h : a ≤ b) : w026530 a ≤ w026530 b := by
  unfold w026530
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain rfl : a = 0 := by omega
    exact le_rfl
  · calc (2 * a) ^ (a + 1) ≤ (2 * b) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2 * b) ^ (b + 1) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w306507 : w231388 := by
  intro A C hS hN N M
  induction N with
  | zero => intro c u0 _ _; exact ⟨Nat.factorial_pos _, fun k k' _ _ _ => by simp [w449845]⟩
  | succ N ih =>
    intro c u0 hc hu
    refine ⟨Nat.factorial_pos _, ?_⟩
    by_cases h : c (Fin.last N) = 0
    · have w573381 := (ih (fun i => c i.castSucc) (fun i => u0 i.succ) (fun i => hc _) (fun i => hu _)).2
      have hB : w315025 A C N M + 1 ≤ w315025 A C (N + 1) M := by
        unfold w315025
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      have hd : w558593 N ∣ w558593 (N + 1) :=
        Nat.factorial_dvd_factorial (w807252 (Nat.factorial_le (Nat.le_succ N)))
      intro k k' hk hk' hm
      obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
      rw [hS N c u0 h, hS N c u0 h]
      exact w573381 k k' (by omega) (by omega)
        (Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.of_dvd hd hm))
    · have hB : w558593 (N + 1) * (w822122 A C (N + 1) M + 1) ≤ w315025 A C (N + 1) M := by
        unfold w315025
        rw [Finset.sum_range_succ _ (N + 1)]; omega
      intro k k' hk hk' hm
      exact hN N M c u0 h hc hu k k' (by omega) (by omega) hm

end w439130.v447140.v804606
