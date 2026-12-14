module
public import P.M08893
public import P.M50171
public import P.M90324
public import P.M11284

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w849039
variable [w439130.w181769.v080436]
open w903466 w181844
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : w991617 s m q q')
include h
end Box
theorem _root_.w439130.w181769.w984633 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p : w353565 C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [w439130.w181769.w163605 7 (w439130.w181769.w056155 (by norm_num))] with s w513829 p
  exact_mod_cast (w513829.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.w439130.w181769.w487545 (n C₀ : ℕ)
    [w439130.w181769.w488775 (n : ℝ)] [w439130.w181769.w488775 (C₀ : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ p : w353565 C₀ s.J,
    v364617 ((p.1 : ℕ) ^ n) s.lam (w439130.w181769.v066965 s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (w439130.w181769.v594492 s) := by
  filter_upwards [w439130.w181769.w659038,
    w439130.w181769.w580555,
    w439130.w181769.w213420 1 (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w028810 (n * (C₀ + 1)) (w439130.w181769.w671588 n C₀),
    w439130.w181769.w861565 1 2 (w439130.w181769.w056155 (by norm_num)) (w439130.w181769.v836415 (by intro _ _; omega)),
    w439130.w181769.w194841 80 (w439130.w181769.w056155 (by norm_num)),
    w439130.w181769.w163605 2 (w439130.w181769.w056155 (by norm_num))] with
    s w946225 ⟨ht, w326185, w308795⟩ w176568 hn hl h80 w513829 p
  have w632629 : 0 < s.J := by linarith
  have w308160 : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have w503663 : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (w439130.w181769.v594492 s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (w439130.w181769.v594492 s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left w946225 (by positivity)
  have w536605 : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (w439130.w181769.v594492 s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (w439130.w181769.v594492 s)) := by gcongr
      _ ≤ (w439130.w181769.v594492 s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨w308160.le, by unfold w439130.w181769.v066965; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, w536605⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := w176568 _ _ (by positivity) share (w536605.trans (by linarith))
    rw [Sc.w109547, pow_one, pow_one, ← le_div_iff₀' w308160] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.w439130.w181769.w186729 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w439130.w181769.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.w181769.v620471, ∀ (p : w353565 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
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
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end w357961.w080701.w849039
