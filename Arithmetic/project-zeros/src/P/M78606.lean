module

public import P.M58192

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w354751

theorem w741055 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (w388578 : ι → ℕ) [∀ i, NeZero (w388578 i)],
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (∀ i, w388578 i * E.Υ ≤ E.top) →
      Real.log (Fintype.card (∀ i, w778835 E.w.D (w388578 i))) ≤ E.sc.T ^ 2 := by
  intro κ
  refine ⟨κ + 7, fun E hE => ?_⟩
  intro ι _ _ w388578 _ hι hqX
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) w512847
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have hP : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.w982104
  have hP0 : (0 : ℝ) < E.P := by linarith
  have w190203 : ∀ i, (0 : ℝ) < w388578 i := fun i => Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne (w388578 i)))
  have hcard : (Fintype.card (∀ i, w778835 E.w.D (w388578 i)) : ℝ) = ∏ i, (w388578 i : ℝ) ^ Fintype.card E.w.D := by
    simp [Fintype.card_pi, Fintype.card_fun, ZMod.card, w778835]
  have w142431 : ∀ i, Real.log (w388578 i) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    intro i
    have h1 : w388578 i ≤ E.top :=
      le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne E.Υ))) (hqX i)
    calc Real.log (w388578 i) ≤ Real.log (E.top : ℕ) := Real.log_le_log (w190203 i) (by exact_mod_cast h1)
      _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
        rw [w541013.top]
        push_cast
        rw [Real.log_pow]
  have hdP : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    have h1 := Real.log_le_log (pow_pos hP0 _) E.pow_le
    rw [Real.log_pow] at h1
    exact h1.trans ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hK : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ E.Z ^ 5 by positivity)
    have h2 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ w081952
    linarith
  have w011886 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have h7 : 2 * E.Z ^ 5 * E.Z ≤ E.Z ^ 7 :=
    calc 2 * E.Z ^ 5 * E.Z = 2 * E.Z ^ 6 := by ring
      _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
      _ = E.Z ^ 7 := by ring
  rw [hcard, Real.log_prod (fun i _ => (pow_pos (w190203 i) _).ne')]
  simp_rw [Real.log_pow]
  calc _ ≤ ∑ _i : ι, 2 * E.Z ^ 5 * E.Z := Finset.sum_le_sum fun i _ =>
        calc (Fintype.card E.w.D : ℝ) * Real.log (w388578 i)
            ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) :=
              mul_le_mul_of_nonneg_left (w142431 i) (Nat.cast_nonneg _)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
          _ ≤ (2 * E.Z ^ 5) * E.Z :=
              mul_le_mul hK hdP (mul_nonneg (Nat.cast_nonneg _) w011886) (by positivity)
    _ = (Fintype.card ι : ℝ) * (2 * E.Z ^ 5 * E.Z) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ E.Z ^ κ * (2 * E.Z ^ 5 * E.Z) := mul_le_mul_of_nonneg_right hι (by positivity)
    _ ≤ E.Z ^ κ * E.Z ^ 7 := mul_le_mul_of_nonneg_left h7 (by positivity)
    _ = E.Z ^ (κ + 7) := by rw [pow_add]
    _ ≤ E.sc.T := hE.2.1
    _ ≤ E.sc.T ^ 2 := by nlinarith

end w354751

end w920300.w541013

end
