import P.M69322

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace w018216.v568754
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

open Filter Topology in
theorem w894543 : v132643 → v773960 → w654583 := by
  intro m0 w066881 de hde
  obtain ⟨C, w066881⟩ := w066881 de (by omega)
  have D2 : (2 : ℝ) ≤ de := by exact_mod_cast hde
  have w109557 : (0 : ℝ) < de := by linarith
  refine ⟨max C 1, le_max_right _ _, fun K _ _ f => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, ne, w942729⟩ := m0 K de f
  have it : ∀ v, v ≠ 0 → ∀ n, f.v089970^[n] v ≠ 0 := fun v w573381 n => by
    induction n with
    | zero => exact w573381
    | succ n ih => rw [Function.iterate_succ_apply']; exact ne _ ih
  have s0 : 0 ≤ v115716 f := add_nonneg (Nat.cast_nonneg _) (logHeight_nonneg _)
  have w858269 : 0 ≤ max C 1 * v115716 f := by positivity
  have step : ∀ v, v ≠ 0 → ∀ n : ℕ, dist (logHeight (f.v089970^[n] v) / (de : ℝ) ^ n)
      (logHeight (f.v089970^[n + 1] v) / (de : ℝ) ^ (n + 1)) ≤ max C 1 * v115716 f / 2 / 2 ^ n := fun v w573381 n => by
    have h := (w066881 K f _ (it v w573381 n)).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) s0)
    rw [dist_comm, Real.dist_eq, Function.iterate_succ_apply', show logHeight (f.v089970 (f.v089970^[n] v)) / (de : ℝ) ^ (n + 1) -
      logHeight (f.v089970^[n] v) / (de : ℝ) ^ n = (logHeight (f.v089970 (f.v089970^[n] v)) - de * logHeight (f.v089970^[n] v)) /
        (de : ℝ) ^ (n + 1) by field_simp; ring, abs_div, abs_of_pos (pow_pos w109557 _), div_div, ← pow_succ']
    exact div_le_div₀ w858269 h (by positivity) (pow_le_pow_left₀ zero_le_two D2 _)
  have lim : ∀ v, v ≠ 0 → Tendsto (fun n : ℕ => logHeight (f.v089970^[n] v) / (de : ℝ) ^ n) atTop (𝓝 (w573381 f v)) :=
    fun v w573381 => (cauchySeq_of_le_geometric_two (step v w573381)).tendsto_limUnder
  have scale : ∀ v (c : K), c ≠ 0 → w573381 f (c • v) = w573381 f v := fun v c hc => by
    have : ∀ n, ∃ c' : K, c' ≠ 0 ∧ f.v089970^[n] (c • v) = c' • f.v089970^[n] v := fun n => by
      induction n with
      | zero => exact ⟨c, hc, rfl⟩
      | succ n ih =>
        obtain ⟨c', h', e⟩ := ih
        exact ⟨c' ^ de, pow_ne_zero _ h', by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, w942729]⟩
    unfold w573381
    congr 1
    funext n
    obtain ⟨c', h', e⟩ := this n
    rw [e, logHeight_smul_eq_logHeight _ h']
  intro v h0
  refine ⟨lim v h0, ge_of_tendsto' (lim v h0) fun n => div_nonneg (logHeight_nonneg _) (by positivity), ?_, ?_,
    scale v, ?_⟩
  · have := dist_le_of_le_geometric_two_of_tendsto₀ (step v h0) (lim v h0)
    rwa [dist_comm, Real.dist_eq, Function.iterate_zero_apply, pow_zero, div_one] at this
  · refine tendsto_nhds_unique (lim _ (ne v h0)) ?_
    refine ((((tendsto_add_atTop_iff_nat 1).2 (lim v h0))).const_mul (de : ℝ)).congr fun n => ?_
    rw [Function.iterate_succ_apply, pow_succ]
    field_simp
  · obtain ⟨c, hc, e⟩ := w300491.w317189 h0
    rw [e, scale v c hc]

end w018216.v568754
