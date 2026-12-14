module
public import P.M72878

@[expose] public section

noncomputable section
namespace w439130.v875870.w110534
open NumberField Module w439130.v875870

variable {F : Type} [Field F] [NumberField F]
private theorem w376933 {a : ℝ} (ha : 0 < a) : 1 ≤ max a a⁻¹ := by
  rcases le_total a 1 with h | h
  · exact le_max_of_le_right (one_le_inv₀ ha |>.mpr h)
  · exact le_max_of_le_left h

theorem v750086 (w : w877358 F) (x y : F) : w.norm (x * y) = w.norm x * w.norm y := by
  rcases w with v | v
  · simp only [w877358.norm, map_mul, mul_pow]
  · simp only [w877358.norm, map_mul]

theorem v862194 (w : w877358 F) (x : F) : w.norm x⁻¹ = (w.norm x)⁻¹ := by
  rcases w with v | v
  · simp only [w877358.norm, map_inv₀, inv_pow]
  · simp only [w877358.norm, map_inv₀]

theorem v466085 (w : w877358 F) (x : F) : 0 ≤ w.norm x := by
  rcases w with v | v
  · exact pow_nonneg (apply_nonneg v x) _
  · exact apply_nonneg v x

theorem v627964 (w : w877358 F) (x : F) : w.norm x = 0 ↔ x = 0 := by
  rcases w with v | v
  · simp only [w877358.norm, pow_eq_zero_iff InfinitePlace.mult_ne_zero, map_eq_zero]
  · simp only [w877358.norm, map_eq_zero]

theorem v789241 (w : w877358 F) (x y : F) : w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y) := by
  rcases w with v | v
  · have h2 : w877358.norm (.inl v : w877358 F) ((((2 : ℕ+) : ℕ) : F)) = 2 ^ v.mult := by
      have h := InfinitePlace.map_natCast v 2
      simp only [Nat.cast_ofNat] at h
      simp [w877358.norm, h]
    have hb : (2 : ℝ) ^ v.mult ≤ w877358.bound (.inl v : w877358 F) 2 := by
      rw [w877358.bound, h2]; exact le_max_left _ _
    have hx := apply_nonneg v x
    have hy := apply_nonneg v y
    have hmax : max (v x) (v y) ^ v.mult ≤ max (v x ^ v.mult) (v y ^ v.mult) := by
      rcases max_choice (v x) (v y) with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    have w631905 : v (x + y) ≤ 2 * max (v x) (v y) := by
      calc v (x + y) ≤ v x + v y := v.1.add_le x y
        _ ≤ max (v x) (v y) + max (v x) (v y) := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max (v x) (v y) := by ring
    calc w877358.norm (.inl v : w877358 F) (x + y) = v (x + y) ^ v.mult := rfl
      _ ≤ (2 * max (v x) (v y)) ^ v.mult := pow_le_pow_left₀ (apply_nonneg v _) w631905 _
      _ = 2 ^ v.mult * max (v x) (v y) ^ v.mult := mul_pow _ _ _
      _ ≤ w877358.bound (.inl v : w877358 F) 2 * max (v x ^ v.mult) (v y ^ v.mult) :=
        mul_le_mul hb hmax (pow_nonneg (le_max_of_le_left hx) _)
          ((pow_nonneg (by norm_num) _).trans hb)
  · have hpos : 0 < w877358.norm (.inr v : w877358 F) ((((2 : ℕ+) : ℕ) : F)) := by
      exact FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr (PNat.ne_zero 2))
    have hb : 1 ≤ w877358.bound (.inr v : w877358 F) 2 := w376933 hpos
    have hm : 0 ≤ max (v x) (v y) := le_max_of_le_left (apply_nonneg v x)
    calc w877358.norm (.inr v : w877358 F) (x + y) = v (x + y) := rfl
      _ ≤ max (v x) (v y) := FinitePlace.add_le v x y
      _ = 1 * max (v x) (v y) := (one_mul _).symm
      _ ≤ w877358.bound (.inr v : w877358 F) 2 * max (v x) (v y) := mul_le_mul_of_nonneg_right hb hm
end w439130.v875870.w110534
