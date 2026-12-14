module

public import P.M75473
public import P.M97304

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w414654

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

variable {w : w883580.w178017} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem w298626 {S S₁ δ : ℝ} (hr : w142918 S S₁ δ) (v : v617641) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q']
    {Y : w889322 w (w502244.Box fun _ : w386538 Φ β r => q)} {R D o σ : ℝ} (hr1 : 1 ≤ r) (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁)
    (hH : Real.log (∏ _α : w386538 Φ β r, (q : ℝ)) ≤ σ ^ 2) (w753317 : (w288658 β r : ℝ) ≤ S₁) (hRS : R ≤ S₁)
    (hR : (w288658 β r : ℝ) * R + 20 * ((w288658 β r : ℝ) + 1) * σ * (1 + Real.log (σ / δ)) + (w288658 β r : ℝ) + 3 ≤ S₁)
    (hD : (w288658 β r : ℝ) * D + ((w288658 β r : ℝ) + 3) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : v542217 Y R D o) :
    v542217 (w803705 (β := β) v q' Y) (R + 40 * σ * (1 + Real.log (σ / δ)) + 4) (D + 3 * S₁ ^ 6 * Real.log S)
      (o + 6 * δ) := by
  have hδ1 : δ ≤ 1 := hr.w922889
  have w522544 : 0 < δ := lt_of_lt_of_le (by have := hr.w890057; positivity) hr.w458423
  have hS0 : (0 : ℝ) ≤ S / 10 ^ 9 := by have := hr.w414919; positivity
  have w702144 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.w414919])
  have hK : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have w767815 : (w288658 β r : ℝ) = (w021946 β r : ℝ) + 2 * r := by simp [w288658]
  have w701365 : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have w424520 : (0 : ℝ) ≤ w021946 β r := Nat.cast_nonneg _
  rw [w767815] at w753317 hR hD
  have w401770 : (0 : ℝ) < (w021946 β r : ℝ) + 2 * r := by linarith
  have hL : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have hX : 0 ≤ σ * (1 + Real.log (σ / δ)) := by positivity
  have w922055 : 0 ≤ (r : ℝ) * (S₁ ^ 6 * Real.log S) := mul_nonneg (by linarith) hK
  have h1 := w949402 hr (w288658 β r : ℝ≥0) (by simpa [w767815] using w753317) hRS (by
      rcases le_or_gt 0 D with hD0 | hD0
      · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 2 * r - 1) hD0,
          mul_nonneg (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 2 * r + 3) hK]
      · linarith) h
  simp only [NNReal.coe_natCast] at h1
  rw [w767815] at h1
  have h2 := w920300.v173046.w080899 (q' := fun _ : w386538 Φ β r => q') hr v (2 * r : ℝ≥0)
    (by push_cast; linarith) hσ w249129 hH (by push_cast; nlinarith) (by push_cast; nlinarith) h1
  push_cast at h2
  have h3 := w949402 hr ((w288658 β r : ℝ≥0)⁻¹) (by
      simp only [NNReal.coe_inv, NNReal.coe_natCast]
      rw [w767815]
      have := inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (w021946 β r : ℝ) + 2 * r by linarith)
      linarith [hr.w890057]) (by nlinarith) (by nlinarith) h2
  simp only [NNReal.coe_inv, NNReal.coe_natCast] at h3
  rw [w767815] at h3
  refine w975957 h3 ?_ ?_ ?_
  · have key : ((w021946 β r : ℝ) + 2 * r) * R + δ + 20 * ((w021946 β r : ℝ) + 2 * r + 1) * σ * (1 + Real.log (σ / δ)) +
        (w021946 β r : ℝ) + 2 ≤ ((w021946 β r : ℝ) + 2 * r) * (R + 40 * σ * (1 + Real.log (σ / δ)) + 4 - δ) := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (w021946 β r : ℝ) + 2 * r - 1) hX,
        mul_le_mul_of_nonneg_right hδ1 w401770.le]
    have := (inv_mul_le_iff₀ w401770).2 key
    nlinarith
  · have key : ((w021946 β r : ℝ) + 2 * r) * D + S₁ ^ 6 * Real.log S + ((w021946 β r : ℝ) + 2) * (S₁ ^ 6 * Real.log S) ≤
        ((w021946 β r : ℝ) + 2 * r) * (D + 2 * (S₁ ^ 6 * Real.log S)) := by
      nlinarith [mul_nonneg w424520 hK]
    have := (inv_mul_le_iff₀ w401770).2 key
    nlinarith
  · have key : ((w021946 β r : ℝ) + 2 * r) * o + δ + (2 * ((w021946 β r : ℝ) + 2 * r) + (w021946 β r : ℝ) + 3) * δ ≤
        ((w021946 β r : ℝ) + 2 * r) * (o + 5 * δ) := by
      nlinarith [mul_le_mul_of_nonneg_right hδ1 w401770.le, mul_nonneg w424520 w522544.le]
    have := (inv_mul_le_iff₀ w401770).2 key
    nlinarith

end w920300.v468098.w414654
