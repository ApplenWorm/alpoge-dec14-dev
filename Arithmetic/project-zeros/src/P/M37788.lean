module

public import P.M00549
public import P.M79263
public import P.M15028
public import P.M94593
public import P.M79630
public import P.M24056

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w413047 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c → ∀ F : E.w958371, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, E.S.b F.w362432 (E.w306712 (E.ℛ.w293067 F.v116123 F.q F.X)) + (E.A : ℝ) * w225675 F.w660904 ^ 2 -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.Y (F.w890725 j) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := w415458.w693048 hH κ (k + 1)
  obtain ⟨c₂, h₂⟩ := w415458.w336993 hH κ (k + 1)
  obtain ⟨c₃, h₃⟩ := w415458.w010934 hH κ (k + 1)
  obtain ⟨c₄, h₄⟩ := w415458.w117373 hH κ (k + 1)
  obtain ⟨w319233, h₅⟩ := w415458.w896954 hH κ (k + 1)
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ w319233))), ?_⟩
  intro E hE F hM j
  have hU := w415458.w309317 F j
  have e₁ := h₁ E (hE.mono (by omega)) F hM j
  have e₂ := h₂ E (hE.mono (by omega)) F hM j
  have e₃ := h₃ E (hE.mono (by omega)) F hM _ hU
  have e₄ := h₄ E (hE.mono (by omega)) F hM _ hU
  have e₅ := h₅ E (hE.mono (by omega)) F hM
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos w512847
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
