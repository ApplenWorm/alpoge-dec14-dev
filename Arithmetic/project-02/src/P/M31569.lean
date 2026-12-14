import P.M22012

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857
open w772194 (v506607 w142498)

namespace w083442

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n}

theorem w583306 (sh : w742713) (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ) :
    ContinuousOn φ U.Ω := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨r, W, hW, hB⟩ := hB
    have hc : ContinuousOn (v728589 W) U.Ω :=
      w086785.comp_continuousOn
        (continuousOn_pi.2 fun i => (sh n X U hU).2.2.2.2.2.1 (W i) (hW i).1)
    exact (hc.log fun x hx => (hB x hx).1.ne').congr fun x hx => (hB x hx).2
  | zero => exact continuousOn_const
  | add φ ψ _ _ hφ hψ => exact hφ.add hψ
  | smul c φ _ hφ => exact hφ.const_smul c

private theorem w674600 (fl : w458000) (hU : U.w169128) {B : X → ℝ} (hB : U.w026923 B) :
    ∃ (a b : ℕ) (C : ℝ), ∀ x ∈ U.Ω, a * Real.log (v455516 U.Δ (U.p x)) ≤ C + B x ∧
      b * Real.log (v455516 U.Δ (U.p x)) + B x ≤ C := by
  obtain ⟨r, W, hW, hB⟩ := hB
  obtain ⟨a, C, hC, ha⟩ := w712994 fl hU hW fun x hx => (hB x hx).1
  obtain ⟨b, C', hC', hb⟩ := w229665 hW
  refine ⟨a, b * 2, max (Real.log C) (Real.log (r * C' ^ 2)), fun x hx => ?_⟩
  have hρ : 0 < v455516 U.Δ (U.p x) := (w206379 _ _).2 (hU.2.1 x hx)
  obtain ⟨hpos, w434634⟩ := hB x hx
  rw [w434634]
  constructor
  · have h := Real.log_le_log (pow_pos hρ a) (ha x hx)
    rw [Real.log_pow, Real.log_mul hC.ne' hpos.ne'] at h
    linarith [le_max_left (Real.log C) (Real.log (r * C' ^ 2))]
  · have h1 : v455516 U.Δ (U.p x) ^ (b * 2) * v728589 W x ≤ r * C' ^ 2 := by
      calc v455516 U.Δ (U.p x) ^ (b * 2) * v728589 W x = ∑ i, (v455516 U.Δ (U.p x) ^ b * ‖W i x‖) ^ 2 := by
            simp only [v728589, w142498, Finset.mul_sum, mul_pow, pow_mul]
        _ ≤ ∑ _i : Fin r, C' ^ 2 :=
            Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) (hb i x hx) 2
        _ = r * C' ^ 2 := by simp
    have h := Real.log_le_log (mul_pos (pow_pos hρ _) hpos) h1
    rw [Real.log_mul (pow_pos hρ _).ne' hpos.ne', Real.log_pow] at h
    exact h.trans (le_max_right _ _)

private theorem w118020 (fl : w458000) (hU : U.w169128) {k : ℝ}
    (hk : ∀ x ∈ U.Ω, Real.log (v455516 U.Δ (U.p x)) ≤ k) {φ : X → ℝ} (hφ : U.w021741 φ) :
    ∃ A ≥ (0 : ℝ), ∃ C : ℝ, ∀ x ∈ U.Ω, |φ x| ≤ A * (k - Real.log (v455516 U.Δ (U.p x))) + C := by
  induction hφ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨a, b, C, h⟩ := w674600 fl hU hB
    refine ⟨a + b, by positivity, C + (a + b) * |k|, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := h x hx
    have hl := sub_nonneg.2 (hk x hx)
    have hk' : 0 ≤ k + |k| := by linarith [neg_abs_le k]
    have ha : (0 : ℝ) ≤ a := a.cast_nonneg
    have hb : (0 : ℝ) ≤ b := b.cast_nonneg
    have w532320 := abs_nonneg k
    rw [abs_le]
    constructor
    · nlinarith [mul_nonneg hb hl, mul_nonneg ha hk', mul_nonneg hb w532320]
    · nlinarith [mul_nonneg ha hl, mul_nonneg hb hk', mul_nonneg ha w532320]
  | zero => exact ⟨0, le_rfl, 0, fun x _ => by simp⟩
  | add φ ψ _ _ hφ hψ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    obtain ⟨A', hA', C', h'⟩ := hψ
    refine ⟨A + A', by positivity, C + C', fun x hx => ?_⟩
    have := abs_add_le (φ x) (ψ x)
    rw [Pi.add_apply]
    linarith [h x hx, h' x hx]
  | smul c φ _ hφ =>
    obtain ⟨A, hA, C, h⟩ := hφ
    refine ⟨|c| * A, by positivity, |c| * C, fun x hx => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)

theorem w568760 (fl : w458000) (hU : U.w169128) {φ : X → ℝ} (hφ : U.w021741 φ) :
    ∃ a : ℕ, U.Le φ fun x => a * ((U.Δ.totalDegree + 1) * U.α x - Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖) := by
  obtain ⟨K, -, hK⟩ := w748965 U.Δ
  have hk : ∀ x ∈ U.Ω, Real.log (v455516 U.Δ (U.p x)) ≤ Real.log K := fun x hx =>
    Real.log_le_log ((w206379 _ _).2 (hU.2.1 x hx)) (hK _)
  obtain ⟨A, -, C, h⟩ := w118020 fl hU hk hφ
  refine ⟨⌈A⌉₊, ⌈A⌉₊ * Real.log K + C, fun x hx => ?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil A) (sub_nonneg.2 (hk x hx))
  have h2 := (le_abs_self _).trans (h x hx)
  simp only [← w361669 (hU.2.1 x hx)]
  linarith

end w083442

end w439130.w705092.v776857
