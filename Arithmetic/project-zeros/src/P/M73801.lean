module
public import P.M09839
public import P.M03453
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w197462

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857 w920300.v468098 w920300.v468098.w137839 w920300.w651662

theorem w074707 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type}
    [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      (((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ : ℝ≥0) : ℝ) * Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤ w648824.v670591 sc 1 := by
  refine ⟨2, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc hN hR P hP
  have w671688 : Θ ^ 2 ≤ sc.T := hR.env.w412723
  have w112154 : sc.T ^ 2 ≤ h := hR.env.w935568
  have w981415 : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hR.env.w848283
  have w156941 : (w021946 β r : ℝ) ≤ Θ := hR.w776342
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have hr1 : (1 : ℝ) ≤ w021946 β r := by
    have hpos : 0 < 60 * (r : ℝ) / β := by
      have : (1 : ℝ) ≤ r := by exact_mod_cast hN.w879364
      have := hN.w751549
      positivity
    have : 1 ≤ w021946 β r := Nat.one_le_iff_ne_zero.mpr (by
      unfold w021946; exact (Nat.ceil_pos.mpr hpos).ne')
    exact_mod_cast this
  have w650868 : (1 : ℝ) ≤ Θ := hr1.trans w156941
  have w094430 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
  have w768970 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.w694196 P hP).2
  have w463900 : (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ Θ := by
    have := Real.log_le_log w094430 w768970
    have w143865 : (0 : ℝ) ≤ sc.n := by positivity
    nlinarith
  have hr0 : (0 : ℝ) ≤ w021946 β r := by positivity
  have w032394 : w739605 (P : ℕ) (w021946 β r) sc.n ≤ 2 * Θ ^ 4 := by
    unfold w739605
    have hA : (0 : ℝ) ≤ ((w021946 β r : ℝ) + 1) * (w021946 β r : ℝ) ^ 2 := by positivity
    have hB : ((w021946 β r : ℝ) + 1) * (w021946 β r : ℝ) ^ 2 ≤ (Θ + 1) * Θ ^ 2 := by
      have h1 : (w021946 β r : ℝ) + 1 ≤ Θ + 1 := by linarith
      have h2 : (w021946 β r : ℝ) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ hr0 w156941 2
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ((w021946 β r : ℝ) + 1) * (w021946 β r : ℝ) ^ 2 * (sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)
        = ((w021946 β r : ℝ) + 1) * (w021946 β r : ℝ) ^ 2 * ((sc.n : ℝ) * Real.log ((P : ℕ) : ℝ)) := by ring
      _ ≤ ((w021946 β r : ℝ) + 1) * (w021946 β r : ℝ) ^ 2 * Θ := mul_le_mul_of_nonneg_left w463900 hA
      _ ≤ (Θ + 1) * Θ ^ 2 * Θ := mul_le_mul_of_nonneg_right hB (by linarith)
      _ ≤ 2 * Θ ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 3]
  have w977415 : Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n) ≤ 2 * Θ ^ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith [pow_pos (by linarith : (0 : ℝ) < Θ) 4]⟩
  have hρ : (1 : ℝ) ≤ w288658 β r := by
    unfold w288658; push_cast
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hh : 0 < h := hN.h_pos
  have hpos : 0 < w841399 h * w288658 β r := by unfold w841399; positivity
  have hcoe : (((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (w841399 h * w288658 β r))⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, w714283, Real.coe_toNNReal _ hpos.le]
    push_cast; ring
  have hden : 4 * h ≤ 3 * (w841399 h * w288658 β r) := by
    unfold w841399; nlinarith
  rw [hcoe]
  have w404670 : 0 < sc.T := by linarith
  calc (3 * (w841399 h * w288658 β r))⁻¹ * Real.sqrt (w739605 (P : ℕ) (w021946 β r) sc.n)
      ≤ (4 * h)⁻¹ * (2 * Θ ^ 2) := by
        apply mul_le_mul (inv_anti₀ (by positivity) hden) w977415 (Real.sqrt_nonneg _) (by positivity)
    _ ≤ (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) := by
        apply mul_le_mul (inv_anti₀ (by positivity) (by linarith)) (by linarith) (by positivity)
          (by positivity)
    _ ≤ sc.T⁻¹ := by
        rw [show (4 * sc.T ^ 2)⁻¹ * (2 * sc.T) = (2 * sc.T)⁻¹ by field_simp; ring]
        exact inv_anti₀ w404670 (by linarith)
    _ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ ≤ w648824.v670591 sc 1 := by
        unfold w648824.v670591
        apply Real.rpow_le_rpow_of_exponent_le w857782
        norm_num

end w920300.v468098.w197462
