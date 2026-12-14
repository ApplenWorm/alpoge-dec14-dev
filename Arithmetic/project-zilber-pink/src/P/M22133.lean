import P.M27608
import P.M22096

set_option autoImplicit false
noncomputable section
namespace w056784.C.w070671
open w810138 Matrix Complex w810138.w468798.w102622 w299695 w299695.P w299695.P.M
open w810138.w468798 (w541248 sym w624951)

theorem nz (w410163 : w842124) : w070671 := by
  intro g M hM v w573381 z α hα hz h
  have hΛ : w731930 2 (g + 8) ≤ M / 2 := by
    have : 2 * w731930 2 (g + 8) ≤ M := (Nat.mul_le_pow (a := 2) (by norm_num) _).trans hM.1
    omega
  have h2 : (2 : ℝ) ≤ (M / 2 : ℕ) := by exact_mod_cast le_trans (by omega) ((w765902 2 (g + 8)).trans hΛ)
  obtain ⟨b, rfl⟩ : ∃ b : Fin g → ℝ, z = sym v *ᵥ w321856 α + w321856 b :=
    ⟨fun j => (z j).re - ((sym v).map re *ᵥ α) j, funext fun j => Complex.ext (by simp [mulVec, dotProduct])
      (by simpa [mulVec, dotProduct] using congrFun hz j)⟩
  have k := (w410163 g (M / 2) α b [] hΛ hα (by simp) v w573381).2.1
  have t : ∀ F, w385834 M 0 0 F v = w942729 (M / 2) 0 0 F v := fun F => by
    unfold w385834; congr <;> funext j <;> simp
  have e : w942729 (M / 2) α b (fun _ => 1) v = ex (w321856 α ⬝ᵥ sym v *ᵥ w321856 α / 2 + w321856 α ⬝ᵥ w321856 b) *
      w385834 M 0 0 (w337609 ((2 * Real.pi * I) • (sym v *ᵥ w321856 α + w321856 b))) v := by
    rw [t, w546506, w546506, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have c0 : w321856 (0 : Fin g → ℝ) = 0 := funext fun _ => ofReal_zero
    rw [show w321856 (w916375 (M / 2) α n) = w321856 α + w321856 (w916375 (M / 2) 0 n) from funext fun j => by simp [w321856, w916375], c0]
    generalize w321856 (w916375 (M / 2) 0 n) = w
    simp only [w337609, ex, w876608, one_mul, ← exp_add, dotProduct_zero, dotProduct_smul, smul_eq_mul, add_dotProduct,
      dotProduct_add, mulVec_add, w121944 (w622025 v) (w321856 α) w]
    congr 1; ring
  simp only [List.map_nil, List.prod_nil, if_true, e, h, mul_zero, zero_div, zero_sub, norm_neg, norm_one] at k
  rw [le_div_iff₀ (by linarith)] at k
  linarith

end w056784.C.w070671
