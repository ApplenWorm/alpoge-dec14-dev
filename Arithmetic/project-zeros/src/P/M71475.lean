module

public import P.M09698
public import P.M63565

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w579524.mono {c c' : ℕ} {sc : w816080} {g : w566519} (h : w579524 c sc g) (hc : c' ≤ c) : w579524 c' sc g := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  have hβ : 1 ≤ g.β := le_trans h1 h.w654594.2.2.2.1
  have w813904 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hG : (1 : ℝ) ≤ sc.G := le_trans hT sc.w935568
  exact ⟨w111917.mono hc h.w654594, le_trans (pow_le_pow_right₀ w813904 hc) h.w641148,
    le_trans (pow_le_pow_right₀ hG hc) h.w659948, h.w350050⟩

theorem w106515 {C C' c c' r : ℕ} {ε : ℝ} (sc : w816080) (hε : 0 < ε) (hC : C' ≤ C) (hc : c' ≤ c) :
    ((C' : ℝ) / ε) ^ r * sc.T ^ c' ≤ ((C : ℝ) / ε) ^ r * sc.T ^ c := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have w491196 : (C' : ℝ) / ε ≤ C / ε := div_le_div_of_nonneg_right (by exact_mod_cast hC) hε.le
  have h0 : (0 : ℝ) ≤ C' / ε := div_nonneg (Nat.cast_nonneg _) hε.le
  exact mul_le_mul (pow_le_pow_left₀ h0 w491196 r) (pow_le_pow_right₀ hT hc) (by positivity)
    (pow_nonneg (h0.trans w491196) r)

theorem w739493 (ϖ : ℝ≥0) {Θ : ℝ} (hΘ : 1 ≤ Θ) {a b : ℕ} (hab : a ≤ b) :
    (ϖ : ℝ) * Θ ^ a ≤ ϖ * Θ ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΘ hab) ϖ.coe_nonneg

theorem w938305 (sc : w816080) {w223642 : ℝ} (hR : 0 ≤ w223642) {a b : ℕ} (hab : a ≤ b) :
    w223642 * sc.T ^ a ≤ w223642 * sc.T ^ b :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [sc.w487912]) hab) hR

theorem w991617.mono {C c C' c' : ℕ} {sc : w816080} {g : w566519} {ε Θ : ℝ} {r κ m N : ℕ} {ϖ : ℝ≥0}
    {i₀ kl w202795 : ℕ} (h : w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795) (hC : C' ≤ C) (hc : c' ≤ c) :
    w991617 C' c' sc g ε Θ r κ m N ϖ i₀ kl w202795 := by
  have hΘ : (1 : ℝ) ≤ Θ := by linarith [h.w076532]
  refine { h with w655083 := ?_, w241964 := ?_, w265841 := ?_ }
  · exact le_trans (by exact_mod_cast hC) h.w655083
  · exact le_trans (pow_le_pow_right₀ hΘ hc) h.w241964
  · exact le_trans (w106515 sc h.ε_pos hC hc) h.w265841

theorem w354834 (sc : w816080) (k : ℕ) : 0 ≤ w648824.v670591 sc k :=
  Real.rpow_nonneg (by linarith [sc.w487912]) _

theorem w909758 (sc : w816080) (k : ℕ) : w648824.v670591 sc k ≤ 1 := by
  have h3 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.w487912]) (by linarith)

theorem w345579 (sc : w816080) (k : ℕ) : w648824.v670591 sc k ≤ w648824.v670591 sc (k + 1) := by
  unfold w648824.v670591
  apply Real.rpow_le_rpow_of_exponent_le (by linarith [sc.w487912])
  have h0 : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := pow_nonneg (by norm_num) k
  rw [pow_succ]
  nlinarith

variable {w : w883580.w178017} in
theorem Le.v558824 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : w889322 w Γ} {y : w889322 w Δ}
    {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') : Le act ξ y δ' :=
  ⟨h.1, fun A X w611673 => (h.2 A X w611673).trans hδ⟩

theorem w579524.w430472 {c : ℕ} {sc : w816080} {g : w566519} (h : w579524 c sc g) : 1 ≤ g.β * sc.T := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.w487912]
  have h1 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hT
  exact one_le_mul_of_one_le_of_one_le (le_trans h1 h.w654594.2.2.2.1) hT

theorem w518834.mono {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : w518834 K Q) (hK : K' ≤ K) :
    w518834 K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (h i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem w371727 (sc : w816080) {w223642 q : ℝ} (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : w223642 * sc.T ^ b ≤ q) : w223642 * sc.T ^ a ≤ q := by
  rcases le_total 0 w223642 with hR | hR
  · exact le_trans (w938305 sc hR hab) h
  · have := pow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.w487912]) a
    nlinarith

end w920300.Filter
