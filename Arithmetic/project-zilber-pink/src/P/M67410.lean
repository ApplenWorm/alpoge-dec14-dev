module
public import Mathlib
public import P.M38359

@[expose] public section

noncomputable section
namespace w883580.w334753

open w883580.v088177 MeasureTheory Set

theorem w697226 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : (12 : ℝ) ≤ w985889 B₁ := by
  have : (2 : ℝ) ≤ B₁ := by exact_mod_cast hB₁
  simp only [w985889]
  push_cast
  linarith

theorem w671641 {B₁ : ℕ} (hB₁ : 2 ≤ B₁) : 0 < w039292 B₁ := by
  have := Real.log_pos (by linarith [w697226 hB₁] : (1 : ℝ) < w985889 B₁)
  unfold w039292
  linarith

theorem w138201 {f : ℝ → ℝ} (hf : Antitone f) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    h * f (x + h) ≤ ∫ c in x..x + h, f c ∧ ∫ c in x..x + h, f c ≤ h * f x := by
  have hle : x ≤ x + h := by linarith
  constructor
  · have := intervalIntegral.integral_mono_on hle intervalIntegrable_const (hf.intervalIntegrable (μ := MeasureTheory.volume))
      (fun c hc => hf hc.2)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this
  · have := intervalIntegral.integral_mono_on hle (hf.intervalIntegrable (μ := MeasureTheory.volume)) intervalIntegrable_const
      (fun c hc => hf hc.1)
    simpa [intervalIntegral.integral_const, smul_eq_mul] using this

theorem w425311 {f : ℝ → ℝ} (hf : Antitone f) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h * ∑ k ∈ Finset.range n, f (((k + 1 : ℕ) : ℝ) * h) ≤ ∫ c in (0 : ℝ)..(n : ℝ) * h, f c ∧
      ∫ c in (0 : ℝ)..(n : ℝ) * h, f c ≤ h * ∑ k ∈ Finset.range n, f ((k : ℝ) * h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
    have hsplit : ∫ c in (0 : ℝ)..((n + 1 : ℕ) : ℝ) * h, f c =
        (∫ c in (0 : ℝ)..(n : ℝ) * h, f c) + ∫ c in (n : ℝ) * h..(n : ℝ) * h + h, f c := by
      rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (μ := MeasureTheory.volume)) (hf.intervalIntegrable (μ := MeasureTheory.volume)), e1]
    obtain ⟨h1, h2⟩ := w138201 hf ((n : ℝ) * h) hh
    rw [hsplit, Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add, e1]
    constructor <;> linarith [ih.1, ih.2]

theorem w410806 (g : ℕ → ℝ) (n : ℕ) :
    ∑ a ∈ Finset.Icc 1 n, g a = ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

end w883580.w334753
