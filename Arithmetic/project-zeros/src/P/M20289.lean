module

public import P.M06919
public import P.M97234
public import P.M30636
public import P.M57754
public import P.M01985

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w332212 {E : w541013 L} {m r : ℕ} {δ δ' : ℝ} {a : w354910 L} (h : E.w328791 m r δ a) (hδ : δ ≤ δ') :
    E.w328791 m r δ' a := by
  intro q q' _ _ X X' h1 h2 h3 h4 h5
  exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ

theorem w711795 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 F.w391006) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.w017481 (E.S.v885041 (E.v911147 F.σ F.r F.X.w110366)) := by
  intro k
  obtain ⟨k₁, c₁, h₁⟩ := w595988.w446778 hH (k + 1)
  obtain ⟨k₂, c₂, h₂⟩ := w595988.w322587 hH (k + 1)
  obtain ⟨k₃, c₃, h₃⟩ := w595988.w172843 hH (k + 1)
  obtain ⟨k₄, c₄, h₄⟩ := w595988.w228274 hH (k + 1)
  obtain ⟨w405401, w319233, h₅⟩ := w595988.w965817 hH (k + 1)
  refine ⟨max k₁ (max k₂ (max k₃ (max k₄ w405401))), max c₁ (max c₂ (max c₃ (max c₄ w319233))), ?_⟩
  intro E hE F hR
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w512847
  have w528665 : ∀ j, j ≤ max k₁ (max k₂ (max k₃ (max k₄ w405401))) → E.w328791 F.m F.r (E.Z ^ j)⁻¹ (E.w740982 F.v) :=
    fun j hj => w332212 hR (inv_anti₀ (pow_pos w019127 _) (pow_le_pow_right₀ w512847 hj))
  have e₁ := h₁ E (hE.mono (by omega)) F (w528665 k₁ (by omega))
  have e₂ := h₂ E (hE.mono (by omega)) F (w528665 k₂ (by omega))
  have e₃ := h₃ E (hE.mono (by omega)) F (w528665 k₃ (by omega))
  have e₄ := h₄ E (hE.mono (by omega)) F (w528665 k₄ (by omega))
  have e₅ := h₅ E (hE.mono (by omega)) F (w528665 w405401 (by omega))
  have w036682 : 5 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have w806963 : (0 : ℝ) < E.Z ^ k := pow_pos w019127 k
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    have h5 : 5 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one w019127]
      linarith [E.w472339]
    calc (E.Z ^ k)⁻¹ * (5 * E.Z⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left h5 (inv_nonneg.mpr w806963.le)
      _ = (E.Z ^ k)⁻¹ := mul_one _
  have hβ : E.g.β * (5 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    mul_le_mul_of_nonneg_left w036682 E.g.w751549.le
  linarith

end w920300.w541013

end
