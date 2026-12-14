module
public import P.M77306
public import P.M63565
public import P.M11952
public import P.M83637

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section

namespace w883580.Field.w273069

theorem w568124 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.binEntropy x ≤ 3 * √x := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  have ha := w883580.w205811 h0
  have hb := w883580.w409189 (x := x) (by linarith)
  rw [Real.log_inv] at ha hb
  have hsq : √x ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  nlinarith [Real.mul_self_sqrt h0, Real.sqrt_nonneg x]

theorem w482231 {x T u : ℝ} (h0 : 0 ≤ x) (hu : 0 ≤ u) (h12 : x ≤ 1 / 2) (hx : x ≤ u ^ 4)
    (w254762 : x * T ≤ u ^ 2) : w883580.w176568 x T ≤ 2 * u := by
  unfold w883580.w176568
  have hb := w568124 h0 h12
  have hsx : √x ≤ u ^ 2 := by
    rw [show u ^ 2 = √((u ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u ^ 2)])
  rw [show 2 * u = √((2 * u) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
  exact Real.sqrt_le_sqrt (by nlinarith)

end w883580.Field.w273069

namespace w883580.Field.w865716
open w357961 w357961.w080701 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w077896.v374659 {w : w883580.Field.v690086.w178017 L} {G : w865716 (w.v072991 1) w.w809109} {c c' : ℕ} (hcc : c ≤ c') {sc : w816080}
    {g : w566519} {p₀ : v921748 L} {τ₀ τ₁ : L ≃ₐ[ℚ] L} {G₀ e₀ ε₀ : ℝ} (h : G.w077896 w c' sc g p₀ τ₀ τ₁ G₀ e₀ ε₀) :
    G.w077896 w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w462571 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ w857782 hcc
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) h.w654594.1.2.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := by nlinarith
  have w420389 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ w813904 hcc
  exact { h with
    w654594 := ⟨w883580.w111917.mono hcc h.w654594.1, w883580.Field.v690086.w178017.w819806.w635123 w h.w654594.2 w857782 hcc⟩
    w990192 := le_trans w462571 h.w990192
    w627466 := le_trans (mul_le_mul_of_nonneg_left w420389 (pow_nonneg sc.w625194 _)) h.w627466 }

end w883580.Field.w865716
