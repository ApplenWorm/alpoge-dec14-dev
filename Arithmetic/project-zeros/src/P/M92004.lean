module

public import P.M48366
public import P.M02033

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w348364

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017} {sc : w816080} {q Q : ℕ} [NeZero q] [NeZero Q] {a : ℕ → ℝ → ℝ≥0}

theorem w899654 (hT : w841544 sc) (J : w.w514595 sc Q a) :
    w081091 sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have w722820 : 1 ≤ sc.Y := by linarith [sc.w581903]
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, lt_of_lt_of_le (J.supp m μ h).2 sc.w498222⟩
  exact (w957713 J.w321324.1 J.le_one w722820 hs).trans hT.2.1

theorem w502461 (hT : w841544 sc) : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
  Real.one_le_rpow (by linarith [sc.w487912]) (by norm_num)

theorem w572990 (hT : w841544 sc) : 100 * sc.e * sc.T ≤ 1 := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have h2 : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  have h3 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by
    rw [Real.rpow_neg w404670.le]
    norm_cast
  have he : sc.e ≤ (sc.T ^ 2)⁻¹ := hT.2.2.trans (h2.trans h3.le)
  have w251178 : sc.e * sc.T ≤ sc.T⁻¹ := by
    calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right he w404670.le
      _ = sc.T⁻¹ := by field_simp
  have hinv : 100 * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one w404670]
    exact sc.w487912
  nlinarith [w251178, hinv]

theorem w929673 (hT : w841544 sc) (J : w.w514595 sc Q a) {X : w131897 → ZMod Q} (hX : w369767 X) :
    w225675 (J.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (w178017.w514595.w099495 w J hX)).2
  have hg := w899654 hT J
  have h1 := w502461 hT
  have w715732 := w572990 hT
  linarith

theorem w858312 (hT : w841544 sc) (J : w.w514595 sc Q a) {ζ : w551197 w sc q a} (hζ : w464626 ζ)
    {X : w131897 → ZMod q} (hX : w369767 X) : w225675 (ζ.Y X) ^ 2 ≤ 2 * sc.T ^ (1 / 1000 : ℝ) := by
  have h := (abs_le.mp (hζ.w803044 X hX)).2
  have hg := w899654 hT J
  have h1 := w502461 hT
  have w857782 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith [sc.w487912])]
    linarith [sc.w487912]
  linarith

end w920300.w648824.w348364
