import P.M54055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open NumberField Module

private theorem v578396 {m μ ρ₁ ρ₂ a b c i G : ℝ} (hm : 3 ≤ m) (hμ : 1 ≤ μ) (hμ' : (μ - 1) * (6 * (m + 1)) ≤ 1)
    (h₁ : 1 ≤ m * ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) (h₂ : ρ₂ ≤ m) (hi₀ : 0 ≤ i) (hi : i ≤ m) (hG : 0 ≤ G) (ha₀ : 0 ≤ a)
    (ha : a ≤ (i + 1) * (12 * m * G)) (hb : b ≤ ρ₁ * μ * a + 2 * G) (hc : c ≤ ρ₂⁻¹ * μ * b + 2 * G) :
    a ≤ 60 * m ^ 3 * G ∧ b ≤ 60 * m ^ 3 * G ∧ c ≤ (i + 2) * (12 * m * G) ∧ c ≤ 60 * m ^ 3 * G := by
  have m0 : 0 < m := by linarith
  have r₁ : 0 < ρ₁ := by by_contra h; nlinarith
  have r₂ : 0 < ρ₂ := by linarith
  have μ2 : μ ≤ 2 := by nlinarith
  have mG : 0 ≤ m * G := by positivity
  have a₁ : a ≤ (m + 1) * (12 * m * G) := ha.trans (by gcongr)
  have inv : ρ₂⁻¹ ≤ m := by rw [inv_le_iff_one_le_mul₀ r₂]; nlinarith
  have q : ρ₂⁻¹ * ρ₁ ≤ 1 := by rw [inv_mul_le_iff₀ r₂]; linarith
  have w641148 : (m + 2) * (12 * m * G) ≤ 24 * m ^ 2 * G := by nlinarith
  have w765248 : 24 * m ^ 2 * G ≤ 8 * m ^ 3 * G := by nlinarith [mul_nonneg m0.le mG]
  have w792351 : G ≤ m ^ 3 * G := le_mul_of_one_le_left hG (one_le_pow₀ (by linarith))
  have a₂ : a ≤ 24 * m ^ 2 * G := by nlinarith
  have c₁ : c ≤ (i + 2) * (12 * m * G) := by
    have k₁ : ρ₂⁻¹ * μ * b ≤ ρ₂⁻¹ * μ * (ρ₁ * μ * a + 2 * G) := by gcongr
    have k₂ : ρ₂⁻¹ * ρ₁ * (μ * μ * a) ≤ 1 * (μ * μ * a) := by gcongr
    have k₃ : ρ₂⁻¹ * μ * (2 * G) ≤ m * 2 * (2 * G) := by gcongr
    have k₄ : (μ - 1) * (μ + 1) * a ≤ (μ - 1) * 3 * ((m + 1) * (12 * m * G)) := by
      have : 0 ≤ μ - 1 := by linarith
      gcongr; linarith
    have w405401 : (μ - 1) * (6 * (m + 1)) * (6 * (m * G)) ≤ 1 * (6 * (m * G)) := by gcongr
    nlinarith
  refine ⟨by nlinarith, ?_, c₁, ?_⟩
  · have k : ρ₁ * μ * a ≤ m * 2 * (24 * m ^ 2 * G) := by gcongr; linarith
    nlinarith
  · have : (i + 2) * (12 * m * G) ≤ (m + 2) * (12 * m * G) := by gcongr
    nlinarith

theorem w694113 : w844380 → w209888 := by
  intro w523972 K L _ _ _ _ S ρ₁ ρ₂ τ₁ τ₂ x y x' i h₁ h₁₂ h₂ hi g₁ g₂ hx
  have dist := w523972 K L S.s S.s' S.P.p₀ S.P.D S.Λ
  have hU : (0 : ℝ) ≤ S.U := le_trans (Nat.cast_nonneg _) S.hU
  have hm : (3 : ℝ) ≤ S.P.m := by exact_mod_cast S.P.w078760
  have hM : (6 : ℝ) * (S.P.m + 1) + 1 ≤ S.P.M := by exact_mod_cast S.P.hM
  have w064955 : (0 : ℝ) < S.P.M - 1 := by linarith
  have hμ : S.P.v665522 - 1 = 1 / (S.P.M - 1) := by unfold w478944.v665522; field_simp; ring
  have hE : (60 : ℝ) * S.P.m ^ 3 * S.P.w950745 * S.P.s₁ ≤ S.P.E := by unfold w478944.w950745; exact_mod_cast S.P.hE
  have hs : S.P.s₀ ≤ S.P.s₁ := by
    have := S.P.hs₁; have := S.P.hm; have := Nat.le_self_pow two_ne_zero S.P.s₀; omega
  have w465394 : (0 : ℝ) < S.P.E := by
    have hM : 0 < S.P.M := by have := S.P.hM; omega
    have hs₁ : 0 < S.P.s₁ := by have := S.P.hs₁; omega
    have hm : 0 < S.P.m := by have := S.P.w078760; omega
    exact_mod_cast lt_of_lt_of_le (by positivity) S.P.hE
  obtain ⟨k₁, k₂, k₃, k₄⟩ := v578396 (μ := S.P.v665522) (a := S.P.E * S.A.hh x) (b := S.P.E * S.A'.hh y)
    (c := S.P.E * S.A.hh x') (i := i) (G := S.P.w950745 * S.U) hm (by have := one_div_pos.2 w064955; linarith)
    (by rw [hμ, one_div, inv_mul_le_iff₀ w064955]; linarith) h₁ h₁₂ h₂ (Nat.cast_nonneg _) (by exact_mod_cast hi)
    (by positivity) (mul_nonneg w465394.le (S.A.nonneg x)) (by linarith) (by have := g₁.1.1; simp only at this; linarith)
    (by have := g₂.1.2; simp only at this; linarith)
  have small : ∀ h : ℝ, S.P.E * h ≤ 60 * S.P.m ^ 3 * (S.P.w950745 * S.U) → S.P.s₁ * h ≤ S.U := by
    intro h hh
    refine le_of_mul_le_mul_left ?_ w465394
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg S.P.s₁ : (0 : ℝ) ≤ _), mul_le_mul_of_nonneg_right hE hU]
  obtain ⟨b₁, b₂⟩ := g₁.2 (small _ k₁) (small _ k₂)
  obtain ⟨b₃, b₄⟩ := g₂.2 (small _ k₄) (small _ k₂)
  have w881442 : ∀ τ : w370243 K L, S.w283051 τ x x' ≤ S.v641011 τ (x, y) + S.v641011 τ (x', y) := fun τ => by
    have := (dist (τ.u S.s x) (τ.u S.s' y) (τ.u S.s x')).2.2.1
    rwa [(dist (τ.u S.s' y) (τ.u S.s x') 0).2.1] at this
  have hT : (0 : ℝ) ≤ S.P.T := Nat.cast_nonneg _
  refine ⟨by linarith, le_trans ?_ (small _ k₄), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (S.A.nonneg x')
  · nlinarith [mul_le_mul_of_nonneg_left (w881442 τ₁) hT]
  · nlinarith [mul_le_mul_of_nonneg_left (w881442 τ₂) hT]

end w018216.v568754
