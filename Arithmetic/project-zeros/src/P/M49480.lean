module

public import P.M91504
public import P.M82776

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w964170
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w988617 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r : ℕ) (a : w354910 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → w354910.w662836 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.v886155 m r E.top →
      E.w323743 m a E.top ∧ E.w323743 m a (E.w430760 E.υ) := by
  obtain ⟨c, hc⟩ := w983074.w644046 (L := L)
  refine ⟨c, fun E hE m r a hm w677183 hmn ha hr hS => ?_⟩
  have hadm := hc E hE m r E.top hm w677183 hmn hr hS
  refine ⟨⟨hm, hmn, w677183, ha, hadm⟩, ⟨hm, hmn, w677183, ha, ?_⟩⟩
  obtain ⟨hS1, hS2, -⟩ := hS
  have w460004 : 5 ≤ E.P := E.w982104
  have w202142 : E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have h1 : E.P ^ E.υ ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := by
      have h2 : E.P ^ E.υ ≤ E.P ^ r * E.Υ ^ 2 := by
        show E.P ^ E.υ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2
        calc E.P ^ E.υ ≤ (E.P ^ E.υ) ^ 2 := Nat.le_self_pow (by norm_num) _
          _ ≤ E.P ^ r * (E.P ^ E.υ) ^ 2 := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
      exact h2.trans hS2
    exact (Nat.pow_le_pow_iff_right (by omega)).1 h1
  have w364524 : E.w430760 E.υ * E.Υ = E.top := by
    show E.P ^ (⌈E.Z ^ 5⌉₊ - E.υ) * E.P ^ E.υ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add, Nat.sub_add_cancel w202142]
  have htop : (E.w430760 E.υ : ℝ) * E.Υ = E.top := by exact_mod_cast w364524
  have w747623 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne E.Υ)
  have w206306 : 1 ≤ E.sc.lo := by
    obtain ⟨⟨-, -, -, hβ, hlo, -⟩, -⟩ := E.w654594
    have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
    have w195375 : 1 ≤ E.g.β := le_trans (one_le_pow₀ hT) hβ
    have w813904 : 1 ≤ E.g.β * E.sc.T := by nlinarith
    exact le_trans (one_le_pow₀ w813904) hlo
  have w983297 : E.sc.lo ≤ E.Υ := by
    have h1 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
      have h := E.w512968
      show E.sc.lo ^ 2 ≤ ((E.P ^ E.υ : ℕ) : ℝ)
      push_cast
      exact h
    nlinarith
  have w110546 : (1 : ℝ) ≤ E.w430760 E.υ := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (E.w430760 E.υ))
  refine ⟨?_, ?_⟩
  · rcases lt_or_ge (E.sc.Y ^ m) 0 with hneg | hnn
    · have h : E.sc.Y ^ m * E.sc.lo < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    · have h1 : E.sc.Y ^ m * E.Υ * E.Υ ≤ E.w430760 E.υ * E.Υ := by
        rw [htop]
        nlinarith
      have h2 : E.sc.Y ^ m * E.Υ ≤ E.w430760 E.υ := le_of_mul_le_mul_right h1 (by linarith)
      exact le_trans (mul_le_mul_of_nonneg_left w983297 hnn) h2
  · have hle : (E.w430760 E.υ : ℝ) ≤ E.top := by
      rw [← htop]
      nlinarith
    have w463900 : Real.log (E.w430760 E.υ) ≤ Real.log E.top := Real.log_le_log (by linarith) hle
    have w579870 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
    exact le_trans (mul_le_mul_of_nonneg_left w463900 w579870) hadm.2

end w920300.w541013.w964170

end
