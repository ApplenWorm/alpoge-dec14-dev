import P.M08893
import P.M50171
import P.M90324
import P.M11284

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w849039
variable [w439130.w181769.v080436]
open w903466 w181844
theorem _root_.w439130.w181769.w186729 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (k k' : ℕ), 1 ≤ k →
        k < k' →
    w991617 s ((p.1 : ℕ) ^ n) (s.v115716 n C₀ k') (s.v115716 n C₀ k) := by
  filter_upwards [w439130.w181769.w742222 n (C₀ := C₀) (by omega),
    w439130.w181769.w537993 n (C₀ := C₀) (by omega),
    w439130.w181769.w163605 18 (w439130.w181769.w056155 (by norm_num))] with
    s w104601 ⟨_, _, base⟩ w513829 p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.v929462 n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.v929462 n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have w678616 : ∀ i, 1 ≤ i → s.v929462 n C₀ ≤ s.v115716 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.w361384 _ _ _, s.w361384 _ _ _, fun X hX => (w104601 _ X (w678616 k' (by omega)) hX).2 p,
    fun Y hY => (w104601 _ Y (w678616 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.v115716 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.v115716, Sc.v115716]
    push_cast
    have pow : (1 : ℝ) ≤ s.v929462 n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.v929462 n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.v929462 n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.v929462 n C₀ : ℝ) ^ k * s.v929462 n C₀ := by gcongr
      _ ≤ (s.v929462 n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity)
        (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end w357961.w080701.w849039
