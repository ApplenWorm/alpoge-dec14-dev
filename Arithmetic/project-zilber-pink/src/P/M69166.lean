module
public import Mathlib.NumberTheory.SiegelsLemma

@[expose] public section

namespace w439130.w056416

open Matrix

theorem w959073 {α β : Type*} [Fintype α] [Fintype β] (A : Matrix β α ℤ) (H : ℕ)
    (hA : ∀ i j, |A i j| ≤ H) (hcard : 2 * Fintype.card β ≤ Fintype.card α) (hα : 0 < Fintype.card α) :
    ∃ c : α → ℤ, c ≠ 0 ∧ A *ᵥ c = 0 ∧ ∀ a, |c a| ≤ Fintype.card α * (H + 1) := by
  let _ : SeminormedAddCommGroup (Matrix β α ℤ) := Matrix.seminormedAddCommGroup
  set n := Fintype.card α
  set m := Fintype.card β
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hα
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · have : IsEmpty β := Fintype.card_eq_zero_iff.mp hm0
    obtain ⟨a₀⟩ := Fintype.card_pos_iff.mp hα
    refine ⟨fun _ => 1, Function.ne_iff.mpr ⟨a₀, one_ne_zero⟩, Subsingleton.elim _ _, fun a => ?_⟩
    have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hα
    have h2 : (1 : ℤ) ≤ H + 1 := by linarith [(H.cast_nonneg : (0 : ℤ) ≤ H)]
    rw [abs_one]
    nlinarith
  · have hmn : m < n := by omega
    obtain ⟨t, w846707, htA, w147913⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hmn hm0
    refine ⟨t, w846707, htA, fun a => ?_⟩
    have hAn : ‖A‖ ≤ (H : ℝ) := by
      rw [Matrix.norm_le_iff (by positivity)]
      intro i j
      rw [Int.norm_eq_abs]
      exact_mod_cast hA i j
    have hb1 : (1 : ℝ) ≤ n * max 1 ‖A‖ := one_le_mul_of_one_le_of_one_le hn1 (le_max_left _ _)
    have he : (m : ℝ) / (n - m) ≤ 1 := by
      have hpos : (0 : ℝ) < n - m := by
        rw [sub_pos]
        exact_mod_cast hmn
      rw [div_le_one hpos]
      have : (2 * m : ℝ) ≤ n := by exact_mod_cast hcard
      linarith
    have key : ‖t‖ ≤ (n : ℝ) * (H + 1) := by
      calc ‖t‖ ≤ _ := w147913
        _ ≤ ((n : ℝ) * max 1 ‖A‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 he
        _ = n * max 1 ‖A‖ := Real.rpow_one _
        _ ≤ n * (H + 1) := by
          gcongr
          exact max_le (by linarith [(H.cast_nonneg : (0 : ℝ) ≤ H)]) (by linarith)
    have w630299 : ((|t a| : ℤ) : ℝ) ≤ (n : ℝ) * (H + 1) := by
      rw [Int.cast_abs, ← Int.norm_eq_abs]
      exact (norm_le_pi_norm t a).trans key
    exact_mod_cast w630299

end w439130.w056416
