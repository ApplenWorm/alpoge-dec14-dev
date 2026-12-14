module

public import P.M87689

@[expose] public section

open Finset

namespace w357961

open w080086

namespace w372599

variable {Q : Type} [Fintype Q] [DecidableEq Q]

def w223371 (D : (w651222 → Q) → ℚ) (Z : (w651222 → Q) → ℤ) : Fin 3 → (w651222 → Q) → ℚ :=
  ![(2 : ℚ) • D, fun z => w412903 Q z - 2 * D z - 2 * Z z, fun z => 2 * Z z]

omit [DecidableEq Q] in
theorem w693975 {T : (w651222 → Q) → ℚ} {t : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ t) :
    ∑ z, |(T z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ 4 * t :=
  (sum_le_card_nsmul _ _ _ fun z _ => h z).trans (le_of_eq (by simp))

theorem w869253 (hQ : 2 ≤ Fintype.card Q) {K : ℕ} {D : (w651222 → Q) → ℚ} {Z : (w651222 → Q) → ℤ}
    (hE : ∀ z, |(w412903 Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6)
    (hD : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) :
    v265048 (w223371 D Z) (1 / Fintype.card Q) ((Fintype.card Q : ℝ) ^ (K + 7)) := by
  have c2 : (2 : ℝ) ≤ Fintype.card Q := by exact_mod_cast hQ
  set c : ℝ := (Fintype.card Q : ℝ)
  have c0 : 0 < c := by linarith
  have hK : 1 ≤ c ^ K := one_le_pow₀ (by linarith)
  have w833170 : 1 / c ^ 6 ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (by positivity)
  have hL : ∀ z, |(w223371 D Z 1 z : ℝ)| ≤ 2 * (1 / c ^ 6) ∧ |(w223371 D Z 0 z : ℝ)| ≤
      2 ^ 3 * c ^ K ∧ |(w223371 D Z 2 z : ℝ)| ≤ 2 ^ 3 * c ^ K := fun z => by
    cases abs_le.1 (hE z)
    cases abs_le.1 (hD z)
    obtain ⟨w247127, w187560⟩ : 0 ≤ (w412903 Q z : ℝ) ∧ (w412903 Q z : ℝ) ≤ 1 := by
      unfold w412903; split_ifs <;> norm_num
    simp only [w223371, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul]
    push_cast
    refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
  have hB : c ^ 4 * (2 ^ 3 * c ^ K) ≤ c ^ (K + 7) := by
    rw [show c ^ (K + 7) = c ^ 4 * (c ^ 3 * c ^ K) by ring]
    gcongr
  refine ⟨funext fun z => ?_, fun z => ⟨Z z, by simp [w223371]⟩, ?_,
    div_le_one_of_le₀ (by linarith) (by linarith), one_le_pow₀ (by linarith),
    (w693975 fun z => (hL z).2.1).trans hB, (w693975 fun z => (hL z).2.2).trans hB⟩
  · simp [w223371]; ring
  · refine (w693975 fun z => (hL z).1).trans ?_
    field_simp
    nlinarith [pow_pos c0 4]

theorem w112956 {c : ℝ} {K : ℕ} (hc : 2 * 3 ^ (2 * K + 1 + 2) ≤ c) :
    3 ^ (2 * K + 1 + 2) * (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 ≤ 1 / 2 := by
  have c0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have h : (1 / c) ^ (2 * K + 1) * (c ^ K) ^ 2 = 1 / c := by
    rw [← pow_mul, mul_comm K 2, one_div_pow, pow_succ]; field_simp
  rw [mul_assoc, h, mul_one_div, div_le_iff₀ c0]
  linarith

end w372599

end w357961
