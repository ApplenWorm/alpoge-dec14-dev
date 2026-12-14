module
public import P.M60333

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField Real Module

theorem w488826 : w728003 := by
  rintro ⟨P, f, hf, hP⟩
  have hN : ∀ {F : Type} [Field F] [NumberField F] (x : F), 0 ≤ w647290 x := fun x => by
    unfold w647290
    exact div_nonneg (finsum_nonneg fun v => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have key : ∀ {ε : ℝ}, 0 < ε → ∀ h R : ℝ, (1 - ε / (1 + ε)) * h ≤ R → h ≤ (1 + ε) * R := by
    intro ε hε h R hR
    have hpos : 0 < 1 + ε := by linarith
    rw [show 1 - ε / (1 + ε) = (1 + ε)⁻¹ by field_simp <;> ring] at hR
    calc h = (1 + ε) * ((1 + ε)⁻¹ * h) := by rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ (1 + ε) * R := mul_le_mul_of_nonneg_left hR hpos.le
  refine ⟨?_, ?_⟩
  · intro weak ε hε d
    have hpos : 0 < 1 + ε := by linarith
    obtain ⟨U, C, hU⟩ := weak P 1 0 2 f hf d (ε / (1 + ε)) (div_pos hε hpos)
    obtain ⟨B, hB⟩ := hP U
    refine ⟨max B 0 + (1 + ε) * |C|, ?_⟩
    intro F _ _ hd x h0 h1
    have hx := hN x
    have hD := hL F
    have t0 : 0 ≤ max B 0 * (1 + log |(discr F : ℝ)|) := mul_nonneg (le_max_right _ _) (by linarith)
    have t1 : B ≤ max B 0 * (1 + log |(discr F : ℝ)|) :=
      (le_max_left B 0).trans (le_mul_of_one_le_right (le_max_right _ _) (by linarith))
    have t2 : 0 ≤ (1 + ε) * |C| * (1 + log |(discr F : ℝ)|) :=
      mul_nonneg (mul_nonneg hpos.le (abs_nonneg _)) (by linarith)
    have w823203 : 0 ≤ (1 + ε) * w647290 x := mul_nonneg hpos.le hx
    have w748634 : (1 + ε) * (C * (1 + log |(discr F : ℝ)|)) ≤ (1 + ε) * (|C| * (1 + log |(discr F : ℝ)|)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)) hpos.le
    rcases hB d _ _ hU F hd x h0 h1 with h | h
    · nlinarith
    · have h2 := key hε _ _ h
      nlinarith
  · intro w771921 ε hε d
    have hpos : 0 < 1 + ε := by linarith
    obtain ⟨U, C, hU⟩ := w771921 P 1 0 2 f hf d (ε / (1 + ε)) (div_pos hε hpos)
    obtain ⟨B, hB⟩ := hP U
    refine ⟨max B 0 + (1 + ε) * |C|, ?_⟩
    intro F _ _ hd x h0 h1
    have hx := hN x
    have w546845 : 0 ≤ log |(discr F : ℝ)| / d := div_nonneg (hL F) (Nat.cast_nonneg _)
    have t1 : B ≤ max B 0 := le_max_left B 0
    have t0 : 0 ≤ max B 0 := le_max_right B 0
    have t2 : 0 ≤ (1 + ε) * |C| := mul_nonneg hpos.le (abs_nonneg _)
    have w823203 : 0 ≤ (1 + ε) * (w647290 x + log |(discr F : ℝ)| / d) := mul_nonneg hpos.le (add_nonneg hx w546845)
    have w748634 : (1 + ε) * C ≤ (1 + ε) * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hpos.le
    rcases hB d _ _ hU F hd x h0 h1 with h | h
    · linarith
    · simp only [Nat.cast_one, one_mul] at h
      have h2 := key hε _ _ h
      nlinarith

end w439130.V.w874488
