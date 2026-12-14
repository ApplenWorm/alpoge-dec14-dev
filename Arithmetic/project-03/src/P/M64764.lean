module
public import Mathlib
public import P.M71087

@[expose] public section

noncomputable section

namespace w439130.w250134

open NumberField w351061

variable {F : Type} [Field F] [NumberField F]

theorem w106695 : (0 : ℝ) < Module.finrank ℚ F := by
  exact_mod_cast Module.finrank_pos

theorem w552000 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) w106695.le

@[simp] theorem w158926 : ht (0 : F) = 0 := by simp [ht]

@[simp] theorem w658758 : ht (1 : F) = 0 := by simp [ht]

@[simp] theorem w120988 (x : F) : ht (-x) = ht x := by simp [ht, Height.logHeight₁_neg]

@[simp] theorem w212495 (x : F) : ht x⁻¹ = ht x := by simp [ht, Height.logHeight₁_inv]

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  rw [ht, ht, ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) w106695.le

theorem w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have h := Height.logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at h
  have p := w106695 (F := F)
  rw [ht, ht, ht, div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  simpa [div_eq_mul_inv] using w748277 x y⁻¹

theorem w773028 (x : F) (n : ℕ) : ht (x ^ n) = n * ht x := by
  rw [ht, ht, Height.logHeight₁_pow, mul_div_assoc]

theorem w523381 {α : Type*} (s : Finset α) (x : α → F) : ht (∏ i ∈ s, x i) ≤ ∑ i ∈ s, ht (x i) := by
  simp only [ht, ← Finset.sum_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_prod_le s x) w106695.le

theorem w718574 {α : Type*} (s : Finset α) (x : α → F) :
    ht (∑ i ∈ s, x i) ≤ Real.log s.card + ∑ i ∈ s, ht (x i) := by
  have h := Height.logHeight₁_sum_le s x
  rw [totalWeight_eq_finrank] at h
  have p := w106695 (F := F)
  simp only [ht, ← Finset.sum_div]
  rw [div_le_iff₀ p]
  refine h.trans (le_of_eq ?_)
  field_simp

theorem w229109 (N : ℕ) : ht (N : F) ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have := w718574 (F := F) (Finset.range N) fun _ => 1
    simpa using this

end w439130.w250134
