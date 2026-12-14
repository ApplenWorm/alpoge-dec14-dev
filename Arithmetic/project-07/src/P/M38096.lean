module
public import P.M40328
public import P.M91097
public import P.M02847

@[expose] public section

noncomputable section
namespace w387988.Integral
open NumberField Height Module Polynomial w439130.V w351061 w387988.w897473

theorem w370733 : w127424 := by
  obtain ⟨C, hC, h⟩ := w342706
  refine ⟨C, hC, fun F _ _ a b x y hy hΔ => ⟨w904240 a b x, (h F a b x y hy hΔ).1,
    fun u hu => w036625 hu a b x, (h F a b x y hy hΔ).2, fun E _ _ f => ?_⟩⟩
  have h := w569378 f ![x ^ 6, a ^ 3, b ^ 2]
  have hf : f ∘ ![x ^ 6, a ^ 3, b ^ 2] = ![f x ^ 6, f a ^ 3, f b ^ 2] := by
    ext i; fin_cases i <;> simp
  rw [hf] at h
  simp only [w557612]
  rw [mul_comm (12 : ℝ), mul_comm (12 : ℝ), ← div_div, ← div_div, h]

end w387988.Integral
