module
public import P.M84161
public import P.M06503
public import P.M22128

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.v887503
variable [w439130.v113175.v080436]
open w903466
theorem _root_.w439130.v113175.w803629 : ∀ᶠ s : Sc in w439130.v113175.v620471, w885911 s := by
  filter_upwards [w439130.v113175.w028810 100 (w439130.v113175.w056155 (by norm_num)),
    w439130.v113175.w861565 100 2 (w439130.v113175.w056155 (by norm_num)) (w439130.v113175.v836415 (by intro _ _; omega)),
    w439130.v113175.w580555] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace w885911
variable {s : Sc} (h : w885911 s)
include h
end w885911
theorem _root_.w439130.v113175.w937791 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ)
    [w439130.v113175.w488775 (n : ℝ)] [w439130.v113175.w488775 (C₀ : ℝ)] (hm : m ≤ 2 * n + 51) : ∀ᶠ s : Sc in w439130.v113175.v620471, ∀ k ≤ m,
    400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [w439130.v113175.w537993 n h,
    w439130.v113175.w028810 (400 * ((m + 1) * ((n + 4) * C₀ + 21))) (w439130.v113175.w218897 n C₀ hm),
    w439130.v113175.w028810 1 (w439130.v113175.w056155 (by norm_num))] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.v929462 n C₀ := by
    have := Real.log_le_self (x := s.v929462 n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.w637976 at this
    linarith
  have w462571 : (1 : ℝ) ≤ s.v929462 n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ ^ (m + 1) :=
    calc ((s.v929462 n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.v929462 n C₀ * s.v929462 n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.v929462 n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.v929462 n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.w637976 n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.w637976
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem _root_.w439130.v113175.w026092 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀)
    [w439130.v113175.w488775 (n : ℝ)] : ∀ᶠ s : Sc in w439130.v113175.v620471, 1 ≤ s.v929462 n C₀ := by
  filter_upwards [w439130.v113175.w537993 n h,
    w439130.v113175.w028810 1 (w439130.v113175.w056155 (by norm_num))] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.w637976, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
end w357961.w080701.v887503
