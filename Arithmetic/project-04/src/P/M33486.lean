module
public import P.M98314

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {X X' : Matrix (Fin 2) (Fin 2) ℤ} {τ₁ τ₂ τ₃ : ℍ}

private lemma w521151 {τ : ℍ} {x : ℂ} :
    x ∈ (w177084 τ).lattice ↔ ∃ m n : ℤ, (m : ℂ) + n * τ = x := by
  rw [PeriodPair.mem_lattice]
  simp [w177084]

private lemma w521696 (hX : w891620 X τ₁ τ₂) : (X 1 0 : ℂ) * τ₁ + X 1 1 ≠ 0 := by
  intro h
  have w588651 := congrArg Complex.im h
  have w795422 := congrArg Complex.re h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, coe_re,
    coe_im, zero_mul, add_zero, Complex.zero_im, mul_eq_zero] at w588651
  have hc : X 1 0 = 0 := by
    rcases w588651 with h | h
    · exact_mod_cast h
    · exact absurd h τ₁.im_pos.ne'
  have hd : X 1 1 = 0 := by simpa [hc] using w795422
  have w557112 := hX.1
  rw [Matrix.det_fin_two, hc, hd] at w557112
  simp at w557112

private lemma w929717 (hX : w891620 X τ₁ τ₂) :
    w668754 X τ₁ = X 0 0 - X 1 0 * τ₂ := by
  rw [w668754, div_eq_iff (w521696 hX), Matrix.det_fin_two]
  push_cast
  linear_combination (-(X 1 0 : ℂ)) * hX.2

private lemma w735185 (hX : w891620 X τ₁ τ₂) :
    w668754 X τ₁ * τ₁ = X 1 1 * τ₂ - X 0 1 := by
  rw [w668754, div_mul_eq_mul_div, div_eq_iff (w521696 hX),
    Matrix.det_fin_two]
  push_cast
  linear_combination (X 1 1 : ℂ) * hX.2

theorem w431307 (hX : w891620 X τ₁ τ₂) : w668754 X τ₁ ≠ 0 :=
  div_ne_zero (by exact_mod_cast hX.1.ne') (w521696 hX)

theorem w808334 (hX : w891620 X τ₁ τ₂) :
    w668754 X τ₁ ∈ w036980 (w177084 τ₁) (w177084 τ₂) := by
  intro ω hω
  obtain ⟨m, n, rfl⟩ := w521151.1 hω
  refine w521151.2 ⟨m * X 0 0 - n * X 0 1, n * X 1 1 - m * X 1 0, ?_⟩
  push_cast
  linear_combination (-(m : ℂ)) * w929717 hX - (n : ℂ) * w735185 hX

theorem w957323 (hX : w891620 X τ₁ τ₂) (p : ℕ) [Fact p.Prime]
    (v : Fin 2 → ZMod p) :
    w668754 X τ₁ * w030968 p v τ₁ -
      w030968 p (X.map ((↑) : ℤ → ZMod p) *ᵥ v) τ₂ ∈ (w177084 τ₂).lattice := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp0⟩
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0
  set w := X.map ((↑) : ℤ → ZMod p) *ᵥ v with hw
  have h0 : ((X 0 0 * (v 0).val + X 0 1 * (v 1).val : ℤ) : ZMod p) = (((w 0).val : ℤ) : ZMod p) := by
    simp [hw]
  have h1 : ((X 1 0 * (v 0).val + X 1 1 * (v 1).val : ℤ) : ZMod p) = (((w 1).val : ℤ) : ZMod p) := by
    simp [hw]
  obtain ⟨k₀, hk₀⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h0
  obtain ⟨k₁, hk₁⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have hk₀' := congrArg (Int.cast : ℤ → ℂ) hk₀
  have w107816 := congrArg (Int.cast : ℤ → ℂ) hk₁
  push_cast at hk₀' w107816
  refine w521151.2 ⟨-k₀, k₁, ?_⟩
  rw [w030968, w030968, mul_div_assoc', div_sub_div_same, eq_div_iff hp]
  push_cast
  linear_combination hk₀' - (τ₂ : ℂ) * w107816 - ((v 0).val : ℂ) * w929717 hX +
    ((v 1).val : ℂ) * w735185 hX

theorem w094877 (h₁ : w891620 X τ₁ τ₂) (h₂ : w891620 X' τ₂ τ₃) : w891620 (X' * X) τ₁ τ₃ := by
  refine ⟨by rw [Matrix.det_mul]; exact mul_pos h₂.1 h₁.1, ?_⟩
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
  linear_combination ((X 1 0 : ℂ) * τ₁ + X 1 1) * h₂.2 + ((X' 0 0 : ℂ) - X' 1 0 * τ₃) * h₁.2

theorem w122994 (h₁ : w891620 X τ₁ τ₂) :
    w668754 (X' * X) τ₁ = w668754 X' τ₂ * w668754 X τ₁ := by
  have hc : ((X' * X) 1 0 : ℂ) * τ₁ + (X' * X) 1 1 =
      ((X 1 0 : ℂ) * τ₁ + X 1 1) * ((X' 1 0 : ℂ) * τ₂ + X' 1 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul]
    linear_combination (X' 1 0 : ℂ) * h₁.2
  rw [w668754, w668754, w668754, hc, Matrix.det_mul, Int.cast_mul,
    mul_comm ((X 1 0 : ℂ) * τ₁ + X 1 1), mul_div_mul_comm]

end w387988.v622112
