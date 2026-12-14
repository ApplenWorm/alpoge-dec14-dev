module
public import P.M38826

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w504676

open w883580 w357961 w357961.w080701 w903466

private theorem w595755 {T e : ℝ} {c c₁ : ℕ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ (T ^ c)⁻¹)
    (hc : c₁ + 2 ≤ c) : 100 * e * T ≤ (T ^ c₁)⁻¹ := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hc' : T ^ c₁ * T ^ 2 ≤ T ^ c := by
    rw [← pow_add]
    exact pow_le_pow_right₀ w857782 (by omega)
  have hpc : 0 < T ^ c := by positivity
  have hpc₁ : 0 < T ^ c₁ := by positivity
  have h1 : 100 * e * T ≤ T ^ 2 * (T ^ c)⁻¹ := by
    have w715732 : 100 * T ≤ T ^ 2 := by nlinarith
    have hinv : 0 ≤ (T ^ c)⁻¹ := by positivity
    calc 100 * e * T = (100 * T) * e := by ring
      _ ≤ T ^ 2 * (T ^ c)⁻¹ := mul_le_mul w715732 he he0 (by positivity)
  have h2 : T ^ 2 * (T ^ c)⁻¹ ≤ (T ^ c₁)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hpc, ← div_eq_inv_mul, le_div_iff₀ hpc₁]
    linarith
  linarith

theorem w952485 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g →
    ∀ {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.w514595 sc q a) (X : w131897 → ZMod q), w369767 X →
      w225675 (J.Y X) ^ 2 ≤ w081091 sc.n a a + (sc.T ^ c₁)⁻¹ := by
  refine ⟨c₁ + 2, fun c hc w sc g hR q _ a J X hX => ?_⟩
  have h := J.w099495 w hX
  have w036682 := w595755 sc.w487912 sc.w126749.le hR.1.1 hc
  have h' := (abs_le.mp h).2
  linarith

end w920300.w504676
