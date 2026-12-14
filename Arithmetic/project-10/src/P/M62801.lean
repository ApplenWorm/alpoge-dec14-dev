module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991 Real

private theorem w711749 {A B : ℤ} {X : ℝ} (w418967 : w102580 A B)
    (hA : A ≠ 0) (hB : B ≠ 0) (hD : w160820 A B ≠ 0)
    (hN : (w825106 A B : ℝ) ≤ X) (w570746 : X ^ 2 < ((|A| ^ 3 : ℤ) : ℝ)) :
    w706682 X (X ^ 2) A B := by
  refine ⟨w418967, hA, hB, hD, hN, ?_⟩
  have h : ((|A| ^ 3 : ℤ) : ℝ) = ((A.natAbs ^ 3 : ℕ) : ℝ) := by
    push_cast [Nat.cast_natAbs]; rfl
  calc X ^ 2 ≤ ((A.natAbs ^ 3 : ℕ) : ℝ) := h ▸ w570746.le
    _ ≤ w326043 A B := by exact_mod_cast le_max_left _ _

theorem w410012 : w722246 := by
  intro w329265 C hC n X hX S hS
  have w966046 : 0 < X := zero_lt_one.trans_le hX
  have w671926 : ∀ q ∈ S, q.1 ≠ 0 := fun q hq h => by
    have := (hS q hq).2.2.2
    rw [h] at this
    norm_num at this
    nlinarith
  set ε : ℝ := 1 / ((n : ℝ) + 1)
  have w857992 := w329265 n X hX (S.filter fun q => q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact ⟨(hS q hq).1, Or.inr hB, (hS q hq).2.1, (hS q hq).2.2.1⟩
  have w684133 := hC n X (X ^ 2) hX (one_le_pow₀ hX) (S.filter fun q => ¬q.2 = 0) fun q hq => by
    obtain ⟨hq, hB⟩ := Finset.mem_filter.mp hq
    exact w711749 (hS q hq).1 (w671926 q hq) hB (hS q hq).2.1 (hS q hq).2.2.1
      (hS q hq).2.2.2
  have w462571 : X ^ ((1 : ℝ) / 2 + ε) ≤ X ^ ((2 : ℝ) / 3 + ε) :=
    rpow_le_rpow_of_exponent_le hX (by norm_num)
  have w909057 : C n * X ^ (1 + ε) * (X ^ 2) ^ (-(1 : ℝ) / 6) = C n * X ^ ((2 : ℝ) / 3 + ε) := by
    rw [mul_assoc, ← rpow_natCast X 2, ← rpow_mul w966046.le, ← rpow_add w966046]
    congr 2
    push_cast
    ring
  rw [← Finset.card_filter_add_card_filter_not (s := S) fun q : ℤ × ℤ => q.2 = 0]
  push_cast
  calc _ ≤ (w096023 n : ℝ) * X ^ ((1 : ℝ) / 2 + ε) + C n * X ^ ((2 : ℝ) / 3 + ε) :=
        add_le_add w857992 (w909057 ▸ w684133)
    _ ≤ _ := by
      rw [add_mul]
      gcongr

end w387988.w007212
