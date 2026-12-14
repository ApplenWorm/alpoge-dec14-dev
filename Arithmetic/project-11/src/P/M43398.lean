import P.M93886
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
open _root_.NumberField

theorem w999525 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} (hS : w790070 A)
    (hP : w560610 C) (w665134 : w914527) (hNe : w354325) (w368621 : w672945) :
    w006829 (w559087 A C) := by
  intro n q d t hn K _ _ hd L hgen x hx w740289 w619423
  obtain ⟨w262360, hD0, _, hLr⟩ := w368621 K n q L ∅
  have w314453 : 1 ≤ w767044 L := by simp only [w767044]; linarith
  have w846707 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have w819175 : (0 : ℝ) ≤ C n q := Nat.cast_nonneg _
  have w943180 : ((2 * (t + 1) * C n q + 1 : ℕ) : ℝ) ≤ w559087 A C n q d t := by
    exact_mod_cast le_max_right _ _
  have haS : ((A n q d (2 * t + 1) : ℕ) : ℝ) ≤ w559087 A C n q d t := by
      exact_mod_cast le_max_left _ _
  push_cast at w943180
  have w350689 : (1 : ℝ) ≤ w559087 A C n q d t := by nlinarith
  have hpos : 0 ≤ (w559087 A C n q d t : ℝ) * w767044 L := by positivity
  have hx0 : 0 ≤ v818239 x := by linarith
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have w592256 := w665134 K n q L x
  by_cases hq : q ≤ n
  · have w516914 : (q : ℝ) ≤ n := by exact_mod_cast hq
    have : ((q : ℝ) - n - 1 / ((t     : ℝ) + 1)) * v818239 x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg  (by linarith) hx0
    linarith
  push_neg at hq
  have hn1 : 1 ≤ n := le_trans (by norm_num) hn
  have w364312 : w224273 L ≤ (w559087 A C n q d t : ℝ) * w767044 L := by
    have : w224273 L ≤ w767044 L := by simp only [w767044]; linarith
    nlinarith
  have w328808 : ∀ j, L j ⬝ᵥ x ≠ 0 := fun j =>
    w740289 (L j) (hNe K n q L hn1 hq.le hgen j) ((hLr j).trans w364312)
  obtain ⟨T, w254510, w461042, hfr, hineq⟩ := hP K n q L hn1 hq hgen x hx w328808
  have w318764 : (A n q d (2 * t + 1) : ℝ) * w767044 L ≤ (w559087 A C n q d t : ℝ) * w767044 L :=
    mul_le_mul_of_nonneg_right haS (by linarith)
  have w480449 : ∀ y : Fin n → K, y ≠ 0 → v818239 y ≤ (A n q d (2 * t + 1) : ℝ) * w767044 L → y ⬝ᵥ x ≠ 0 :=
    fun y hy h => w740289 y hy (h.trans w318764)
  have w529567 : (A n q d (2 * t + 1) : ℝ) * w767044 L < v818239 x := lt_of_le_of_lt w318764 w619423
  have key := hS n q d (2 * t + 1) hn K hd L x hx w480449 w529567 T w254510 w461042 hfr
  have hcast : (((2 * t + 1 : ℕ) : ℝ) + 1) = 2 * ((t : ℝ) + 1) := by push_cast; ring
  rw [hcast] at key
  have w436837 : (C n q : ℝ) * w767044 L * (2 * ((t : ℝ) + 1)) ≤ v818239 x := by
    have : (2 * ((t : ℝ) + 1) * C n q + 1) * w767044 L ≤ (w559087 A C n q d t : ℝ) * w767044 L :=
      mul_le_mul_of_nonneg_right w943180 (by linarith)
    nlinarith
  have w862800 : (C n q : ℝ) * w767044 L ≤ (1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1))) * v818239 x := by
    have hdiff : 1 / ((t : ℝ) + 1) - 1 / (2 * ((t : ℝ) + 1)) = 1 / (2 * ((t : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    exact w436837
  nlinarith

end w403962.w560503
