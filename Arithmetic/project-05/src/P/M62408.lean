module
public import P.M70360

@[expose] public section

noncomputable section

namespace w439130.w165611

open MvPolynomial

private theorem w873391 {F : Type} [Field F] {δ : ℕ} {P f : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous δ) (hf : f.IsHomogeneous δ) (hd : f ∣ P) : ∃ a : F, P = C a * f := by
  obtain ⟨q, rfl⟩ := hd
  by_cases h0 : f * q = 0
  · exact ⟨0, by rw [h0, C_0, zero_mul]⟩
  have w029106 : f ≠ 0 := left_ne_zero_of_mul h0
  have w190203 : q ≠ 0 := right_ne_zero_of_mul h0
  have w795580 := totalDegree_mul_of_isDomain w029106 w190203
  rw [hP.totalDegree h0, hf.totalDegree w029106] at w795580
  have hq : q = C (q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  exact ⟨q.coeff 0, by rw [mul_comm, ← hq]⟩

theorem w523918 : w931157 := by
  intro hrel F _ δ f P₀ P₁ hP₀ hP₁ heq
  have hr := hrel F δ f
  obtain ⟨a₀, ha₀⟩ := w873391 hP₀ (f.homogeneous 0)
    (hr.dvd_of_dvd_mul_right ⟨P₁, by rw [heq, mul_comm]⟩)
  obtain ⟨a₁, ha₁⟩ := w873391 hP₁ (f.homogeneous 1)
    (hr.symm.dvd_of_dvd_mul_right ⟨P₀, by rw [← heq, mul_comm]⟩)
  by_cases h₀ : f.form 0 = 0
  · exact ⟨a₁, by rw [ha₀, h₀, mul_zero, mul_zero], ha₁⟩
  by_cases h₁ : f.form 1 = 0
  · exact ⟨a₀, ha₀, by rw [ha₁, h₁, mul_zero, mul_zero]⟩
  refine ⟨a₀, ha₀, ?_⟩
  rw [ha₁]
  congr 1
  rw [ha₀, ha₁] at heq
  have h : C a₀ * (f.form 0 * f.form 1) = C a₁ * (f.form 0 * f.form 1) := by
    rw [← mul_assoc, heq]; ring
  rw [mul_left_inj' (mul_ne_zero h₀ h₁)] at h
  exact h.symm

end w439130.w165611
