module
public import P.M92117
public import P.M45132
public import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w883580.Field.v690086.w993584.w685347
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : w178017 L} {c c₂ cF : ℕ} {sc : w816080} {g : w566519} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA w563421 : κ → ℕ} {S : κ → v088177 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, w131897 → w778835 w.D (q α)}
  {V : ∀ α, w131897 → Θ α} {Ps : Finset (v921748 L)}

open Classical in
theorem w814699 : ∀ c₂ cF : ℕ, 10 ≤ c₂ → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA w563421 : κ → ℕ) (S : κ → v088177 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.w464112 sc (q α) (fun τ' => (w148808 σ (g.w368565 (iA α) (w563421 α)) (S α) τ').w321324))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, w131897 → w778835 w.D (q α)) (V : ∀ α, w131897 → Θ α) (Ps : Finset (v921748 L)) (s : κ → v921748 L → ℝ),
      w572497 w c sc g σ iA w563421 S q X V Ps s →
    ∀ U : w202108 w c c₂ cF sc g σ iA w563421 S q J X V Ps, letI := U.lv.w536504; ∀ m : ℝ, 0 ≤ m → m ≤ g.β * sc.T →
      m * sc.T ^ (-10 : ℤ) + 2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 ≤ g.β / (4 * sc.T) := by
  intro c₂ cF hc₂
  obtain ⟨c₆, h₆⟩ := w016114 (L := L) c₂ cF hc₂
  refine ⟨max 10 c₆, ?_⟩
  intro c hc w sc g σ κ _ _ iA w563421 S q _ J Θ _ _ _ X V Ps s hyp U
  letI := U.lv.w536504
  intro m hm0 hm
  have w450995 : 10 ≤ c := (le_max_left _ _).trans hc
  have w833170 : c₆ ≤ c := (le_max_right _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : 0 < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w971392 : sc.T ^ c ≤ g.β := hyp.w654594.1.2.2.2.1
  have w517762 : sc.T ^ 10 ≤ g.β := le_trans (pow_le_pow_right₀ w857782 w450995) w971392
  have w254702 : w225675 (U.lv.Λ.v749107 U.lv.w117843) ≤ sc.T ^ 3 := by
    have h2 := h₆ c w833170 w sc g σ κ iA w563421 S q J Θ X V Ps s hyp U
    have h0 : 0 ≤ w225675 (U.lv.Λ.v749107 U.lv.w117843) := w603083 _
    by_contra hcon
    push_neg at hcon
    have h3 : 0 ≤ sc.T ^ 3 := by positivity
    have : (sc.T ^ 3) ^ 2 < w225675 (U.lv.Λ.v749107 U.lv.w117843) ^ 2 := by nlinarith
    have w911673 : (sc.T ^ 3) ^ 2 = sc.T ^ 6 := by ring
    linarith
  have w829029 : w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 ≤ sc.T ^ 3 := le_trans (w560912.w257955 (w322504.w948958.trans w.W.mass) _) w254702
  have w216720 : 16 * sc.T ^ 4 ≤ sc.T ^ 10 := by
    have w911673 : (16 : ℝ) ≤ sc.T ^ 6 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ w857782 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 6 * sc.T ^ 4 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w911673 (by positivity)
  have w944431 : 8 * sc.T ^ 2 ≤ sc.T ^ 10 := by
    have w376869 : (8 : ℝ) ≤ sc.T ^ 8 := le_trans (by norm_num) (le_trans hT (le_self_pow₀ w857782 (by norm_num)))
    have : sc.T ^ 10 = sc.T ^ 8 * sc.T ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right w376869 (by positivity)
  have w814361 : 0 ≤ g.β := le_trans (by positivity) w517762
  have hA : m * sc.T ^ (-10 : ℤ) ≤ g.β / (8 * sc.T) := by
    rw [zpow_neg, zpow_ofNat]
    have h1 : m * (sc.T ^ 10)⁻¹ ≤ g.β * sc.T * (sc.T ^ 10)⁻¹ :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have : g.β * sc.T * (8 * sc.T) = g.β * (8 * sc.T ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left w944431 w814361
  have hB : 2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 ≤ g.β / (8 * sc.T) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 2 * w225675 (U.lv.Λ.v749107 U.lv.w117843).w219048 * (8 * sc.T) ≤ 2 * sc.T ^ 3 * (8 * sc.T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : 2 * sc.T ^ 3 * (8 * sc.T) = 16 * sc.T ^ 4 := by ring
    linarith
  have hsum : g.β / (8 * sc.T) + g.β / (8 * sc.T) = g.β / (4 * sc.T) := by
    field_simp; ring
  linarith

end w883580.Field.v690086.w993584.w685347
