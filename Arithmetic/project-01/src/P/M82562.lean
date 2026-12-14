import P.M14342
import P.M80776
import P.M86088
import P.M38581
import P.M08198

namespace w595962

open Height Module

theorem w792528 (h : w313156.v878938 ∨ w439130.w611278.w566884) :
    ∃ M C, w528229 M C ∧ ∀ g, w586307 g ∣ M g := by
  rcases h with ⟨e, _, h⟩ | h
  · exact ⟨_, _, w796635 h, w429577 e⟩
  choose M hM h using fun g => h g 1 one_pos
  have ne (g) : 8 * w586307 g * M g ≠ 0 := mul_ne_zero (by unfold w586307; positivity) (hM g).ne'
  choose C hC using fun g => h g _ (ne g).bot_lt (dvd_mul_left _ _)
  refine ⟨_, fun g d => g + 1 + ⌈C g d⌉₊, fun g => ⟨ne g, (dvd_mul_right _ _).mul_right _, fun L _ _ z => ?_⟩,
    fun g => (dvd_mul_left _ _).mul_right _⟩
  obtain ⟨y, hy, e⟩ := z.w191294 (ne g)
  have := e ▸ (hC g _ _ z.w499241 L _ y rfl hy).trans (add_le_add_right (Nat.le_ceil _) _)
  have l : 0 ≤ Real.log |(NumberField.discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  push_cast
  nlinarith [logHeight_nonneg z.y, mul_nonneg ⌈C g (finrank ℚ L)⌉₊.cast_nonneg l, g.cast_nonneg (α := ℝ)]

theorem w616985 (h : w313156.v878938 ∨ w439130.w611278.w566884) : w431242 ∧ w411132 :=
  have ⟨_, _, h, level⟩ := w792528 h
  have k := w374160 w941310 w952398 h level
  ⟨k, w139523 k⟩

end w595962
