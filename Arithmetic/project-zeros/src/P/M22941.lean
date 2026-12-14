module

public import P.M95856
public import P.M09036
public import P.M14906

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w010136
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w154215 (E : w541013 L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 ≤ E.Z ^ 2 := by
  have hD : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
    rw [w920300.v476373.w862178.w419637 E.w]
    have h5 := E.w982104
    have h1 : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) < ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast h1
    linarith [E.pow_le]
  have hK : (E.w646443 : ℝ) ≤ E.Z := by
    have h2 := E.w477225
    have : E.w646443 ≤ E.g.K := by
      rw [E.w749008]
      exact Nat.le_mul_of_pos_left _ (by omega)
    exact le_trans (by exact_mod_cast this) E.w755441
  have w019127 : 0 ≤ E.Z := by linarith [E.w472339]
  calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 ≤ E.Z * E.Z := mul_le_mul hD hK (Nat.cast_nonneg _) w019127
    _ = E.Z ^ 2 := by ring

end w920300.w541013.w010136

end

