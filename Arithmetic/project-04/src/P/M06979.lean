module
public import P.M40439

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma w573089 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

theorem w141894 {W₁ W₂ : WeierstrassCurve ℂ}
    (h : ∀ L₁ L₂ : PeriodPair, w266749 W₁ L₁ → w266749 W₂ L₂ → ∀ α : ℂ,
      (∀ ω ∈ L₁.lattice, α * ω ∈ L₂.lattice) → α = 0)
    (Λ₁ Λ₂ : PeriodPair) (h₁ : w266749 W₁ Λ₁) (h₂ : w266749 W₂ Λ₂) (τ₁ τ₂ : ℍ)
    (hτ₁ : (τ₁ : ℂ) = Λ₁.ω₁ / Λ₁.ω₂) (hτ₂ : (τ₂ : ℂ) = Λ₂.ω₁ / Λ₂.ω₂)
    (X : Matrix (Fin 2) (Fin 2) ℤ) : ¬ w891620 X τ₁ τ₂ := by
  rintro ⟨w557112, hX⟩
  have hw₁ := w573089 Λ₁
  have hw₂ := w573089 Λ₂
  have hμ : (X 0 0 : ℂ) - X 1 0 * τ₂ ≠ 0 := by
    intro h0
    have w588651 := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re, zero_mul,
      add_zero, zero_sub, Complex.zero_im, neg_eq_zero, mul_eq_zero, Int.cast_eq_zero] at w588651
    have hc : X 1 0 = 0 := w588651.resolve_right (UpperHalfPlane.im_pos τ₂).ne'
    have ha : X 0 0 = 0 := by
      simpa [hc] using h0
    rw [Matrix.det_fin_two, ha, hc] at w557112
    simp at w557112
  refine div_ne_zero (mul_ne_zero hμ hw₂) hw₁
    (h Λ₁ Λ₂ h₁ h₂ (((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂) ?_)
  intro ω hω
  obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hω
  refine PeriodPair.mem_lattice.mpr ⟨m * X 1 1 - n * X 1 0, n * X 0 0 - m * X 0 1, ?_⟩
  have e₁ : Λ₁.ω₁ = τ₁ * Λ₁.ω₂ := by rw [hτ₁]; field_simp
  have e₂ : Λ₂.ω₁ = τ₂ * Λ₂.ω₂ := by rw [hτ₂]; field_simp
  have key : ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ / Λ₁.ω₂ * (m * (τ₁ * Λ₁.ω₂) + n * Λ₁.ω₂) =
      ((X 0 0 : ℂ) - X 1 0 * τ₂) * Λ₂.ω₂ * (m * τ₁ + n) := by
    field_simp
  rw [e₁, e₂, key]
  push_cast
  linear_combination (-(m : ℂ) * Λ₂.ω₂) * hX

end w387988
