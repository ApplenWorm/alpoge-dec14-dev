module

public import P.M02292
public import P.M49267
public import P.M90828
public import P.M97787
public import P.M02788
public import P.M90095

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w262893.w332212 {E : w541013 L} {m r : ℕ} {δ δ' : ℝ} {a : w354910 L} (h : E.w328791 m r δ a)
    (hδ : δ ≤ δ') : E.w328791 m r δ' a := by
  intro q q' _ _ X X' hq hq' hX hX' hpr
  exact le_trans (h q q' X X' hq hq' hX hX' hpr) hδ

theorem w315354 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 F.u) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 F.w653813) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := w262893.w982513 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := w262893.w768007 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := w262893.w217649 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := w262893.w363571 hH (k + 1)
  obtain ⟨w405401, w319233, h₅⟩ := w262893.w915865 hH (k + 1)
  obtain ⟨w020633, c₆, h₆⟩ := w262893.w655309 hH (k + 1)
  refine ⟨k₁ + k₂ + k₃ + k₄ + w405401 + w020633, c₁ + c₂ + c₃ + c₄ + w319233 + c₆, ?_⟩
  intro E hE F hR
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w528665 : ∀ k₀ : ℕ, k₀ ≤ k₁ + k₂ + k₃ + k₄ + w405401 + w020633 → E.w328791 F.m F.r (E.Z ^ k₀)⁻¹ (E.w740982 F.v) := by
    intro k₀ hk₀
    refine w262893.w332212 hR ?_
    exact inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ (by linarith) hk₀)
  have s₁ := h₁ E (hE.mono (by omega)) F (w528665 k₁ (by omega))
  have s₂ := h₂ E (hE.mono (by omega)) F (w528665 k₂ (by omega))
  have s₃ := h₃ E (hE.mono (by omega)) F (w528665 k₃ (by omega))
  have s₄ := h₄ E (hE.mono (by omega)) F (w528665 k₄ (by omega))
  have s₅ := h₅ E (hE.mono (by omega)) F (w528665 w405401 (by omega))
  have s₆ := h₆ E (hE.mono (by omega)) F (w528665 w020633 (by omega))
  have hb : 0 < E.g.β := E.g.w751549
  have hi : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (by linarith) k)
  have w222497 : E.Z⁻¹ * 6 ≤ 1 := by
    calc E.Z⁻¹ * 6 = 6 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have w032394 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 6 = (E.g.β * (E.Z ^ k)⁻¹) * (E.Z⁻¹ * 6) := by
          rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left w222497 (mul_pos hb hi).le
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end w920300.w541013

end
