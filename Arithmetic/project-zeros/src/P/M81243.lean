module
public import P.M91504
public import P.M42036
public import P.M40757

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w184827.w902757
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w283708 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (a : w354910 L) (X : w131897 → w778835 E.w.D q), E.w323743 m a q → w369767 X →
      w225675 (E.ℛ.w293067 a q X) ≤ E.Z ^ 2 := by
  obtain ⟨cG, hG⟩ := w850578 (L := L)
  refine ⟨cG + 2, ?_⟩
  intro E hE m q _ a X hF hX
  have w009678 : 2 ≤ E.w229224 := le_trans (by omega) hE.1
  have w630299 : w733139 E.w E.sc E.w229224 E.B m a := ⟨hF.1, hF.2.1, E.g, E.w654594, E.w989337, hF.2.2.2.1⟩
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) w009678 w630299 w630299 hF.2.2.2.2 hX
  rw [w903466.w206583] at h1
  have w860464 := (abs_le.mp h1).2
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ 1 := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ 2 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 w009678
    have hpos : 0 < E.sc.T ^ E.w229224 := by positivity
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.w229224)⁻¹ * E.sc.T ^ E.w229224 :=
          mul_le_mul he hp (by positivity) (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hg := hG E (w541013.v364617.mono (by omega) hE) m a hF.2.2.2.1 hF.2.2.1
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w934531 : (1 : ℝ) ≤ E.Z ^ 3 := one_le_pow₀ (by linarith)
  have w019326 : E.Z ^ 3 * 100 ≤ E.Z ^ 3 * E.Z :=
    mul_le_mul_of_nonneg_left w512847 (pow_nonneg (by linarith) 3)
  have hsq : w225675 (E.ℛ.w293067 a q X) ^ 2 ≤ (E.Z ^ 2) ^ 2 := by
    have h4 : (E.Z ^ 2) ^ 2 = E.Z ^ 3 * E.Z := by ring
    rw [h4]
    nlinarith
  exact (pow_le_pow_iff_left₀ (w903466.w603083 _) (by positivity) two_ne_zero).1 hsq

end w920300.w541013.w184827.w902757

end
