module
public import P.M17554
public import P.M06348

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

private lemma w401959 (k : ℤ) (X : Matrix (Fin 2) (Fin 2) ℤ) (τ : ℍ) :
    w668754 (k • X) τ = k * w668754 X τ := by
  unfold w668754
  rw [Matrix.det_smul]
  simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_pow]
  rw [show (k : ℂ) * X 1 0 * τ + k * X 1 1 = k * (X 1 0 * τ + X 1 1) by ring, mul_div_mul_comm, sq,
    mul_self_div_self]

private lemma w111848 {X : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ : ℍ} (hX : w891620 X τ₁ τ₂) {k : ℤ}
    (hk : k ≠ 0) : w891620 (k • X) τ₁ τ₂ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.det_smul, Fintype.card_fin]
    exact mul_pos (by positivity) hX.1
  · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
    linear_combination (k : ℂ) * hX.2

private lemma w192876 (τ : ℍ) : w891620 1 τ τ :=
  ⟨by simp, by simp⟩

theorem w768920 {τ₁ τ₂ : ℍ}
    (w672386 : ∀ α : ℂ, (∀ ω ∈ (w177084 τ₁).lattice, α * ω ∈ (w177084 τ₁).lattice) → ∃ n : ℤ, α = n)
    (h : ∃ X, w891620 X τ₁ τ₂) :
    ∃ X₀, w891620 X₀ τ₁ τ₂ ∧ ∀ X, w891620 X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀ := by
  obtain ⟨X, hX⟩ := h
  obtain ⟨β₀, hβ₀, w552367, hgen⟩ := w858658 w672386
    (w808334 hX) (w431307 hX)
  obtain ⟨X₀, w640087, hμ₀⟩ := w346376 hβ₀ w552367
  refine ⟨X₀, w640087, fun Y hY ↦ ?_⟩
  obtain ⟨k, hk⟩ := hgen _ (w808334 hY)
  have w532320 : k ≠ 0 := by
    rintro rfl
    exact w431307 hY (by simpa using hk)
  refine ⟨k, w566508 hY (w111848 w640087 w532320) ?_⟩
  rw [w401959, hμ₀, hk]

theorem w090432 {τ : ℍ}
    (w672386 : ∀ α : ℂ, (∀ ω ∈ (w177084 τ).lattice, α * ω ∈ (w177084 τ).lattice) → ∃ n : ℤ, α = n)
    {X : Matrix (Fin 2) (Fin 2) ℤ} (hX : w891620 X τ τ) : ∃ c : ℤ, X = c • 1 := by
  obtain ⟨c, hc⟩ := w672386 _ (w808334 hX)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact w431307 hX (by simpa using hc)
  refine ⟨c, w566508 hX (w111848 (w192876 τ) hc0) ?_⟩
  rw [w401959, hc]
  simp [w668754]

end w387988.v622112
