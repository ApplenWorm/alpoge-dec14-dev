import P.M46522

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w357961 w357961.w075803 w903466 NumberField v896959 w439130.w906888 w439130.w906888.w682013

namespace w310089

theorem w413219 (e : ℕ) (k : Unit) (i : Fin e) : (w645948.ev 0 e k i).natAbs ≤ 1 := by
  rw [w645948.w606511]
  rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
  · simp [h]
  · simp [zero_pow h.ne']

end w310089

theorem w984048 : ∀ (_ : w439130.w906888.v602443.w514021.w538283), w296078 := by
  intro w858821 A e S hS
  have h := w858821 A (w645948.ev 0 e) S 1 hS one_ne_zero (w310089.w413219 e)
  simp only [Nat.cast_one, Real.log_one, mul_zero, zero_add, Fintype.card_unit, Fintype.card_fin] at h
  linarith

end w439130.w906888.v602443.w237942
