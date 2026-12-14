module
public import P.M75473

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w990366

open w920300.v468098

def w595104 (η : ℝ) (r : ℕ) (k₀ : ℤ) : w189047 := fun j k =>
  if (k₀ ≤ k ∧ k < w517947 η) ∧ j < r then 1 else 0

theorem w584014 (η : ℝ) (r : ℕ) (k₀ : ℤ) : (w595104 η r k₀).v364617 r k₀ (w517947 η) := by
  refine ⟨fun k => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hjk => ?_⟩
  · intro i j hij
    simp only [w595104]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (lt_of_le_of_lt hij h1.2) (by omega)
  · simp only [w595104]; split_ifs <;> simp
  · simp only [w595104]; split_ifs with h
    · omega
    · rfl
  · simp only [w595104] at hjk
    split_ifs at hjk with h
    · exact h.1
    · exact absurd rfl hjk

theorem w755627 {h η β : ℝ} {r : ℕ} {Φ : Type} {k₀ : ℤ} (hk : k₀ ≤ 0) (hr : 1 ≤ r) (hη : 0 < η)
    (x : w386538 Φ β r) (j : ℕ) (k : ℤ) : w772776 (β := β) h η k₀ x j k ≤ w595104 η r k₀ j k := by
  have hρ : (0 : ℝ≥0) < (w288658 β r : ℝ≥0) := by
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast this
  set ω := v599355.w929785 r η k₀ (x.1.2 : ℕ) with hω
  have w424390 : ∀ i j k, r ≤ j → v599355.v407895 r i j k = 0 := by
    intro i j k hj
    simp only [v599355.v407895, Real.toNNReal_eq_zero, sub_nonpos]
    rw [le_div_iff₀ (by exact_mod_cast hr)]
    have : (r : ℝ) ≤ j := by exact_mod_cast hj
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    linarith
  have hom1 : ∀ i j k, v599355.v407895 r i j k ≤ 1 := by
    intro i j k
    simp only [v599355.v407895]
    rw [Real.toNNReal_le_one]
    have : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    linarith
  have w700684 : ω j k ≤ 1 := by
    simp only [hω, v599355.w929785]
    split_ifs
    · exact hom1 _ _ _
    · exact le_rfl
    · exact zero_le_one
    · exact zero_le_one
  have w038838 : (¬ (k₀ ≤ k ∧ k < w517947 η) ∨ r ≤ j) → ω j k = 0 := by
    intro hc
    simp only [hω, v599355.w929785]
    split_ifs with h1 h2 h3
    · rcases hc with hc | hc
      · exact absurd ⟨hk.trans h1.1, h1.2⟩ hc
      · exact w424390 _ _ _ hc
    · rcases hc with hc | hc
      · exact absurd ⟨h2.1, h2.2.trans_le (Int.ceil_nonneg (div_nonneg (Real.log_nonneg one_le_two) hη.le))⟩ hc
      · omega
    · rfl
    · rfl
  simp only [w772776, w137839, w595104]
  split_ifs with hw
  · rw [div_le_one hρ]
    have hb : w858668 h η β r k₀ ω j k ≤ 1 := by
      simp only [w858668]; split_ifs
      · exact w700684
      · exact le_rfl
      · exact zero_le_one
      · exact zero_le_one
    have hc : w593578 h η β r k₀ ω j k ≤ 2 * r := by
      simp only [w593578]; split_ifs
      · calc (r : ℝ≥0) * ω j k ≤ r * 1 := mul_le_mul_of_nonneg_left w700684 (by positivity)
          _ ≤ 2 * r := by rw [mul_one]; exact le_mul_of_one_le_left (by positivity) one_le_two
      · push_cast [Nat.cast_sub (by omega : j ≤ 2 * r)]
        exact tsub_le_self
      · exact bot_le
      · exact bot_le
    calc ((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * w858668 h η β r k₀ ω j k + w593578 h η β r k₀ ω j k
        ≤ ((w021946 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) * 1 + 2 * r := add_le_add (mul_le_mul_of_nonneg_left hb (by positivity)) hc
      _ ≤ (w288658 β r : ℝ≥0) := by
        rw [mul_one]
        have : w021946 β r - (x.2 : ℕ) + 2 * r ≤ w288658 β r := by unfold w288658; omega
        exact_mod_cast this
  · have h0 : ω j k = 0 := w038838 (by by_contra hc; push Not at hc; exact hw ⟨hc.1, hc.2⟩)
    have hb : w858668 h η β r k₀ ω j k = 0 := by
      simp only [w858668]; split_ifs with h1 h2 h3 <;> first | exact h0 | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    have hc : w593578 h η β r k₀ ω j k = 0 := by
      simp only [w593578]; split_ifs with h1 h2 h3 <;> first | (rw [h0, mul_zero]) | rfl | (exfalso; exact hw ⟨h2, h3⟩)
    rw [hb, hc, mul_zero, zero_add, zero_div]

end w920300.v468098.w990366
