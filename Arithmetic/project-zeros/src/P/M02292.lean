module

public import P.M58109
public import P.M63740
public import P.M68487
public import P.M25643
public import P.M06227

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w982513 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ F : E.w168529, E.w328791 F.m F.r (E.Z ^ k')⁻¹ (E.w740982 F.v) →
      E.S.b F.B (E.S.v885041 (F.u)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.v885041 (F.u ⊞₂ w262893.w536291 F)) := by
  intro k
  obtain ⟨κ, cs, hs⟩ := w599604.v022429 hH
  obtain ⟨w595371, cr, hr⟩ := w118307 (L := L) κ (k + 1)
  obtain ⟨w244205, co, ho⟩ := w599604.w775305 hH (w595371 + 1)
  obtain ⟨cp, hp⟩ := w599604.v585129 hH (w595371 + 1)
  obtain ⟨cl, hl⟩ := w599604.v739766 hH (k + 1)
  refine ⟨w244205, cs + cr + co + cp + cl, ?_⟩
  intro E hE F hR
  obtain ⟨hy0, w286368, hu0, w916552, hw0, hwn⟩ := hs E (hE.mono (by omega)) F
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : (0 : ℝ) < E.Z := by linarith
  have hb : 0 < E.g.β := E.g.w751549
  have ho' := ho E (hE.mono (by omega)) F hR
  have hp' := hp E (hE.mono (by omega)) F
  have hl' := hl E (hE.mono (by omega)) F
  have w222497 : 2 * E.Z⁻¹ ≤ 1 := by
    calc 2 * E.Z⁻¹ = 2 / E.Z := by ring
      _ ≤ 1 := by rw [div_le_one w019127]; linarith
  have h2 : 2 * (E.Z ^ (w595371 + 1))⁻¹ ≤ (E.Z ^ w595371)⁻¹ := by
    have hi : 0 ≤ (E.Z ^ w595371)⁻¹ := inv_nonneg.2 (pow_nonneg w019127.le _)
    calc 2 * (E.Z ^ (w595371 + 1))⁻¹ = (E.Z ^ w595371)⁻¹ * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.Z ^ w595371)⁻¹ * 1 := mul_le_mul_of_nonneg_left w222497 hi
      _ = (E.Z ^ w595371)⁻¹ := mul_one _
  have w799057 : w530770 (E.S.v040221 (w599604.u₀ F)) (E.S.v040221 (w599604.w539138 F)) - w530770 (w599604.u₀ F) (w599604.w539138 F) ≤
      (E.Z ^ w595371)⁻¹ := by linarith
  have w815496 := hr E (hE.mono (by omega)) F.B (w599604.u₀ F) (w599604.w539138 F) hy0 hu0 hw0 w286368 w916552 hwn w799057
  rw [w599604.w337902, ← w599604.v102015] at w815496
  have w032394 : E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have hi : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg hb.le (inv_nonneg.2 (pow_nonneg w019127.le _))
    calc E.g.β * (E.Z ^ (k + 1))⁻¹ * 2 = (E.g.β * (E.Z ^ k)⁻¹) * (2 * E.Z⁻¹) := by rw [pow_succ, mul_inv]; ring
      _ ≤ (E.g.β * (E.Z ^ k)⁻¹) * 1 := mul_le_mul_of_nonneg_left w222497 hi
      _ = E.g.β * (E.Z ^ k)⁻¹ := mul_one _
  linarith

end w920300.w541013.w262893

end
