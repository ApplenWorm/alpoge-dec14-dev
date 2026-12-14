module

public import P.M65327

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w418820

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

theorem w278051 (P : w189047) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0) :
    w189047.w321324 (fun j k => f (P j k)) h η = fun j μ => f (P.w321324 h η j μ) := by
  funext j μ
  unfold w189047.w321324
  split_ifs <;> simp [hf]

theorem w514791 {P : w189047} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.v364617 m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : f 0 = 0)
    (hmono : Monotone f) (hle : ∀ x, x ≤ 1 → f x ≤ 1) : w189047.v364617 (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hmono.comp_antitone (h1 k), fun j k => hle _ (h2 j k), fun j k hj => by simp [h3 j k hj, hf],
    fun j k hjk => h4 j k fun h0 => hjk (by simp [h0, hf])⟩

theorem w467688 {σ : Type} {T lo U : ℝ} (hT : 10 ≤ T) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (w908310 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q₀ Q₂ : σ → ℕ, (∀ α, 0 < Q₀ α) ∧ (∀ α, 0 < Q₂ α) ∧ (∀ α, q α ≤ Q₀ α) ∧
      (∀ α, (Q₀ α : ℝ) * T ^ 10 ≤ Q₂ α) ∧
      (∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U + 30 * Real.log T) ∧
      (∀ α, lo ≤ Real.log (Q₂ α) ∧ Real.log (Q₂ α) ≤ U + 30 * Real.log T) := by
  have w404670 : 0 < T := by linarith
  have w180663 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have w777271 : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w480655 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast (NeZero.pos (q α))
  have w713750 : ∀ α, (q α : ℝ) ≤ Real.exp (U - 30 * Real.log T) := fun α => by
    rw [← Real.exp_log (w480655 α)]
    exact Real.exp_le_exp.mpr (by linarith [w908310 α])
  have w580945 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.mpr (by linarith)
  have w957931 : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (by linarith)
  set N : ℕ := ⌈T ^ 10⌉₊ with hN
  have hN1 : (T ^ 10 : ℝ) ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) ≤ 2 * T ^ 10 := by
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ T ^ 10 by positivity)
    linarith
  have w128625 : (0 : ℝ) < N := by linarith
  refine ⟨fun α => max (q α) ⌈Real.exp lo⌉₊, fun α => max (q α) ⌈Real.exp lo⌉₊ * N, fun α => ?_, fun α => ?_,
    fun α => le_max_left _ _, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · exact lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)
  · exact Nat.mul_pos (lt_of_lt_of_le (NeZero.pos (q α)) (le_max_left _ _)) (by exact_mod_cast w128625)
  · push_cast
    exact mul_le_mul_of_nonneg_left hN1 (by positivity)
  all_goals
    have hB1 : 1 ≤ Real.exp (U - 30 * Real.log T) :=
      le_trans (by exact_mod_cast NeZero.one_le) (w713750 α)
    have hc : (⌈Real.exp lo⌉₊ : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      have := Nat.ceil_lt_add_one (Real.exp_pos lo).le
      linarith
    have hM : ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      push_cast
      exact max_le (by linarith [w713750 α]) hc
    have w931902 : (0 : ℝ) < ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) :=
      lt_of_lt_of_le (w480655 α) (by exact_mod_cast le_max_left _ _)
    have w888618 : lo ≤ Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) := by
      calc lo = Real.log (Real.exp lo) := (Real.log_exp lo).symm
        _ ≤ _ := Real.log_le_log (Real.exp_pos lo)
          ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _))
    have w974735 : Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) ≤ Real.log 2 + (U - 30 * Real.log T) := by
      calc _ ≤ Real.log (2 * Real.exp (U - 30 * Real.log T)) := Real.log_le_log w931902 hM
        _ = _ := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  · exact ⟨w888618, by linarith⟩
  · have w728137 : Real.log (((max (q α) ⌈Real.exp lo⌉₊ * N : ℕ)) : ℝ) =
        Real.log ((max (q α) ⌈Real.exp lo⌉₊ : ℕ) : ℝ) + Real.log N := by
      rw [Nat.cast_mul, Real.log_mul w931902.ne' w128625.ne']
    have w160814 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
    have w288344 : Real.log N ≤ Real.log 2 + 10 * Real.log T := by
      calc Real.log N ≤ Real.log (2 * T ^ 10) := Real.log_le_log w128625 hN2
        _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    rw [w728137]
    exact ⟨by linarith, by linarith⟩

end w920300.v468098.w418820
