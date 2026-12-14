import P.M68960
import P.M71087
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace w403962.w525494

open NumberField

theorem w038229 (F : Type) [Field F] [NumberField F] (y : F) :
    w351061.ht (y + 1) ≤ w351061.ht y + Real.log 2 ∧ w351061.ht (2 * y) ≤ w351061.ht y + Real.log 2 ∧
      w351061.ht y⁻¹ = w351061.ht y ∧ w351061.ht (y ^ 2) = 2 * w351061.ht y ∧
      w351061.ht (-y) = w351061.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have w731930 : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, w731930] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, w731930] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold w351061.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem w005537 {F : Type} [Field F] [NumberField F] (y : F) :
    w351061.ht (2 * (1 + y)⁻¹ - 1) ≤ w351061.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := w038229 F y
  obtain ⟨-, -, B, -, -⟩ := w038229 F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := w038229 F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := w038229 F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := w038229 F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := w038229 F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc w351061.ht (2 * (1 + y)⁻¹ - 1) = w351061.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ w351061.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ w351061.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ w351061.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = w351061.ht y + 3 * Real.log 2 := by ring

theorem w693243 {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * w351061.ht X - 5 ≤ w351061.ht (w760411 X) ∧ w351061.ht (w760411 X) ≤ 2 * w351061.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have w463900 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with w850221
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [w850221, add_sub_cancel]
    field_simp
    ring
  have w061242 : w760411 X = -(Y ^ 2) + 1 := by
    rw [w760411, w850221]
    field_simp
    ring
  have hY := w005537 Y
  rw [hXY] at hY
  have hX' := w005537 X
  rw [← w850221] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := w038229 F Y
  obtain ⟨w383021, -, -, -, -⟩ := w038229 F (-(Y ^ 2))
  obtain ⟨-, -, -, -, w851666⟩ := w038229 F (Y ^ 2)
  obtain ⟨w844658, -, -, -, -⟩ := w038229 F (-w760411 X)
  obtain ⟨-, -, -, -, w486047⟩ := w038229 F (w760411 X)
  rw [← w061242, w851666, hsq] at w383021
  rw [show -w760411 X + 1 = Y ^ 2 by rw [w061242]; ring, w486047, hsq] at w844658
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' w383021 w844658

end w403962.w525494
