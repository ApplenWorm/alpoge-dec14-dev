import P.M76768

noncomputable section
namespace w439130.Flat.One
open w439130.w000119 w439130.w000119.v692232

namespace w874900

theorem w769851 (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : v563674 (t + 1) = 1488 * (t + 2) := by
    simp only [v563674, w246861, w697493, w606390, w030278, w521774]
    ring
  have hk : (v563674 (t + 1) + w030278 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [w030278]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order w671148
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end w874900

open w476934 w874900 in
theorem w593346 : w874900 := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have w367731 : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold w070576 v455516
  rw [w216023, w769851]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, w156174, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [w156174]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w439130.Flat.One
