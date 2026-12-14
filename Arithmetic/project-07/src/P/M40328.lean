module
public import P.M99718

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

variable {F : Type} [Field F] [NumberField F]

theorem w904240 (a b x : F) : 0 ≤ w557612 a b x := by
  unfold w557612
  have : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  exact div_nonneg (logHeight_nonneg _) (by positivity)

theorem w036625 {u : F} (hu : u ≠ 0) (a b x : F) :
    w557612 (u ^ 4 * a) (u ^ 6 * b) (u ^ 2 * x) = w557612 a b x := by
  have h : ![(u ^ 2 * x) ^ 6, (u ^ 4 * a) ^ 3, (u ^ 6 * b) ^ 2] =
      u ^ 12 • ![x ^ 6, a ^ 3, b ^ 2] := by
    ext i; fin_cases i <;> simp <;> ring
  simp only [w557612, h, logHeight_smul_eq_logHeight _ (pow_ne_zero 12 hu)]

end w387988.Integral
