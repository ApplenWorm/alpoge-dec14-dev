module
public import P.M82164

@[expose] public section

noncomputable section

namespace w439130.w203918

open NumberField IsDedekindDomain

private theorem w228634 {a : WithZero (Multiplicative ℤ)} (ha : a ≠ 0) :
    (a ≤ 1 ↔ WithZero.log a ≤ 0) ∧ (a = 1 ↔ WithZero.log a = 0) ∧
      (a < 1 ↔ WithZero.log a < 0) := by
  have h := WithZero.exp_log ha
  refine ⟨?_, ?_, ?_⟩
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_le_exp
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_inj
  · conv_lhs => rw [← h, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp

theorem w672126 : w458479 := by
  intro F _ _ v x hx
  have w573381 : v.valuation F x ≠ 0 := by simpa using hx
  obtain ⟨h1, h2, h3⟩ := w228634 w573381
  refine ⟨h1.trans ?_, h2.trans ?_, h3.trans ?_⟩ <;> simp [w698702]

end w439130.w203918
