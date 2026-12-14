module
public import P.M46962

public section

namespace w439130.w250134.w453766

open Finset

theorem w288973 : w914791 := by
  intro d
  refine ⟨d * 2 ^ ((d + 1) * d) + 1, fun D hD => ?_⟩
  set c := d * 2 ^ ((d + 1) * d) + 1 with hc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hdc : d ≤ c := by
    have : d ≤ d * 2 ^ ((d + 1) * d) := Nat.le_mul_of_pos_right d (Nat.two_pow_pos _)
    omega
  have w220495 : ∀ i ∈ range d, ((2 : ℝ) ^ (d + 1) * D) ^ i ≤ 2 ^ ((d + 1) * d) * (D : ℝ) ^ c := by
    intro i hi
    have w759487 : i < d := mem_range.mp hi
    rw [mul_pow, ← pow_mul]
    gcongr
    · exact one_le_two
    · omega
  calc 1 + ∑ i ∈ range d, ((2 : ℝ) ^ (d + 1) * D) ^ i
      ≤ (D : ℝ) ^ c + ∑ _i ∈ range d, 2 ^ ((d + 1) * d) * (D : ℝ) ^ c :=
        add_le_add (one_le_pow₀ hD1) (sum_le_sum w220495)
    _ = c * (D : ℝ) ^ c := by
        rw [sum_const, card_range, nsmul_eq_mul, hc]
        push_cast
        ring

end w439130.w250134.w453766
