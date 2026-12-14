module
public import P.M01166

public section

namespace w439130.w250134.v370472

open Polynomial

theorem w883216 : w016988 := by
  intro w947525 w084011 p _ k _ b ρ hρ
  obtain ⟨b₀, hb⟩ : ∃ b₀, b.coeff 0 = b₀ := ⟨_, rfl⟩
  obtain ⟨ρ₀, w150613⟩ : ∃ ρ₀, ρ.coeff 0 = ρ₀ := ⟨_, rfl⟩
  rw [w150613] at hρ
  obtain ⟨x, hx⟩ : ∃ x : k[X], C ρ₀⁻¹ * (X - C b₀) = x := ⟨_, rfl⟩
  obtain ⟨w428092, hsymm, w239453, w758933, -⟩ := w947525 p Fact.out k[X]
  have hcomp : (v978183 p (X - 1 : k[X]) 1).comp x = v978183 p (x - 1) 1 := by
    have h := w428092 k[X] (compRingHom x) (X - 1) 1
    simp only [coe_compRingHom_apply] at h
    rwa [sub_comp, X_comp, one_comp] at h
  have w269974 : C ρ₀ * (x - 1) = X - C b₀ - C ρ₀ := by
    rw [← hx, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hρ, C_1, one_mul, mul_one]
  have key : v978183 p (C ρ₀) (C b₀) + v978183 p (X - C b₀ - C ρ₀) (C b₀ + C ρ₀) =
      v978183 p (X - C b₀ - C ρ₀) (C ρ₀) + v978183 p (X - C b₀) (C b₀) := by
    have h := w758933 (C ρ₀) (C b₀) (X - C b₀ - C ρ₀)
    rwa [add_comm (C ρ₀) (C b₀), sub_add_cancel] at h
  have hC : C (v978183 p b₀ ρ₀) = v978183 p (C ρ₀) (C b₀) := by
    rw [hsymm, ← (w947525 p Fact.out k).1 k[X] C]
  unfold w199371 w285178
  rw [WittVector.add_coeff_zero, (w084011 p k b ρ).1, hb, w150613, hx, hcomp, mul_add, ← C_mul,
    mul_div_cancel₀ _ (pow_ne_zero p hρ), C_pow, ← w239453, w269974, mul_one, C_add, C_add, hC,
    C_add, sub_add_eq_sub_sub X]
  linear_combination key

end w439130.w250134.v370472
