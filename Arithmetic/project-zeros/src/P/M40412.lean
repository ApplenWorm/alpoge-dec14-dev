module
public import P.M24752
public import P.M48366
public import P.M44134

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v359527.w664613.w211065

open w883580

theorem w724834 {c₀ : ℕ} {sc : w816080} {g : w566519} (w106278 : w111917 c₀ sc g) : sc.T ^ 2 ≤ g.β := by
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have hx0 : 0 ≤ sc.e / sc.T := div_nonneg sc.w126749.le w404670.le
  have hx : sc.e / sc.T ≤ 1 / sc.T ^ 2 := by
    calc sc.e / sc.T ≤ (1 / sc.T) / sc.T := by gcongr; exact sc.w174030
      _ = 1 / sc.T ^ 2 := by ring
  have hx1 : 1 / sc.T ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [sc.w487912]
  have h4 : (sc.e / sc.T) ^ 4 ≤ 1 / sc.T ^ 2 :=
    calc (sc.e / sc.T) ^ 4 ≤ (sc.e / sc.T) ^ 1 :=
          pow_le_pow_of_le_one hx0 (hx.trans hx1) (by norm_num)
      _ = sc.e / sc.T := pow_one _
      _ ≤ 1 / sc.T ^ 2 := hx
  have hinv : g.β⁻¹ ≤ (sc.T ^ 2)⁻¹ :=
    (w106278.1.2.trans (sc.w840497.trans h4)).trans_eq (one_div _)
  exact (inv_le_inv₀ g.w751549 (by positivity)).1 hinv

theorem w403495 {c₀ c c' : ℕ} {sc : w816080} {g : w566519} (hcc : c' ≤ c) (w106278 : w111917 c₀ sc g)
    (hT : w648824.w841544 sc) (hW : w386538 c sc g sc.T) (hG : (g.β * sc.T) ^ c ≤ sc.G) (hΛ : sc.G ^ c ≤ sc.ω.Λ) :
    w386538 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ sc.G ^ c' ≤ sc.ω.Λ := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) (w724834 w106278)
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have w417284 : 1 ≤ sc.G := w857782.trans sc.w935568
  exact ⟨w920300.v359527.w134787.w377994.w451129 hcc hW, (pow_le_pow_right₀ w813904 hcc).trans hG,
    (pow_le_pow_right₀ w417284 hcc).trans hΛ⟩

theorem w930560 {c₀ : ℕ} {sc : w816080} {g : w566519} (w106278 : w111917 c₀ sc g) (hT : w648824.w841544 sc) {ϖ : ℝ≥0}
    {i₀ R : ℕ} (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hR : (ϖ : ℝ) * sc.G ^ 2 ≤ R)
    (w889387 : (R : ℝ) ≤ sc.G ^ 3) : sc.T ≤ ϖ ∧ (ϖ : ℝ) ≤ sc.G := by
  have hβ := w724834 w106278
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w354342 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.w890138.le)
  have w736210 : 0 < sc.G := by linarith [sc.w935568]
  constructor
  · rw [hϖ]
    have h1 : g.β ≤ g.β * Real.exp (i₀ * g.η) := le_mul_of_one_le_right g.w751549.le w354342
    have h2 : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith
    linarith
  · have h : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := (hR.trans w889387).trans_eq (by ring)
    exact le_of_mul_le_mul_right h (by positivity)

theorem w338500 {c₀ : ℕ} {sc : w816080} {g : w566519} (w106278 : w111917 c₀ sc g) (hT : w648824.w841544 sc) {Θ : ℝ}
    (w813904 : Real.log (g.β * sc.T) ≤ Θ) : sc.T ≤ Real.exp Θ := by
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w195375 : 1 ≤ g.β := le_trans (one_le_pow₀ w857782) (w724834 w106278)
  have hpos : 0 < g.β * sc.T := mul_pos g.w751549 (by linarith)
  have h := (Real.log_le_iff_le_exp hpos).1 w813904
  have h' : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) w195375
  linarith

end w920300.v359527.w664613.w211065

end
