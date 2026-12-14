module
public import P.M37826

@[expose] public section

namespace w387988

variable {p : ℕ} [Fact p.Prime]

private theorem w115428 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨w783849, w254759, w754179, w206190⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [w783849, w254759, w754179, w206190]
theorem w293135 {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have w614099 := e 0 0
  have w704676 := e 0 1
  have w931234 := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at w614099 w704676 w931234
  by_cases w254759 : N 0 1 = 0
  · by_cases w754179 : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          w115428.2 ⟨by ring, by simp [w254759], by simp [w754179], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have w218757 : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -w704676 + (R 0 0 - R 1 1) * w254759
      have w460757 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination w931234 - (R 1 1 - R 0 0) * w754179
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), w115428.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [w254759, mul_zero]
        exact (mul_eq_zero.mp w218757).resolve_right hd
      · rw [w754179, mul_zero]
        exact (mul_eq_zero.mp w460757).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        w115428.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination w614099
      · field_simp
        linear_combination w931234
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      w115428.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -w614099
    · field_simp
      linear_combination -w704676

theorem w480516 {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (w266954 : Commute R N) (w365658 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := w293135 hN w266954
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have w369194 : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← w369194, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := w293135 hR w365658.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end w387988
