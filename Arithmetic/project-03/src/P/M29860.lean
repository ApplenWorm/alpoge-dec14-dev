module
public import P.M41261
public import Mathlib.NumberTheory.Ostrowski
public import Mathlib.Topology.Algebra.Ring.Basic

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783

namespace w495495

variable {L : Type} [Field L] [CharZero L] (w : AbsoluteValue L ℝ)

theorem w883900 (m : ℕ) : 0 < w (m.factorial : L) :=
  w.pos (Nat.cast_ne_zero.mpr m.factorial_ne_zero)

omit [CharZero L] in
theorem w541015 (h : ∀ n : ℕ, w (n : L) ≤ 1) {m d : ℕ} (w424745 : m ≤ d) :
    w (d.factorial : L) ≤ w (m.factorial : L) := by
  obtain ⟨k, hk⟩ := Nat.factorial_dvd_factorial w424745
  rw [hk, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (w.nonneg _) (h k)

theorem w458223 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) {n : ℕ} (hn : 0 < n) : 1 ≤ w (n : L) := by
  rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · have hq : ¬ ∀ k : ℕ, (w.comp (Rat.castHom L).injective) (k : ℚ) ≤ 1 := by
      simpa using h
    simpa using (Rat.AbsoluteValue.one_lt_of_not_bounded hq hn1).le
  · obtain rfl : n = 1 := by omega
    simp

theorem w996735 (h : ¬ ∀ n : ℕ, w (n : L) ≤ 1) (m : ℕ) :
    1 ≤ w (m.factorial : L) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, map_mul]
    exact one_le_mul_of_one_le_of_one_le (w458223 w h k.succ_pos) ih

end w495495

open w495495 in
theorem w514696 : w495495 := by
  intro L _ _ w m d w424745
  by_cases h : ∀ n : ℕ, w (n : L) ≤ 1
  · exact max_le_max le_rfl
      (inv_anti₀ (w883900 w d) (w541015 w h w424745))
  · rw [max_eq_left (inv_le_one_of_one_le₀ (w996735 w h m)),
      max_eq_left (inv_le_one_of_one_le₀ (w996735 w h d))]

end w439130.v262029.w988133.v625783
