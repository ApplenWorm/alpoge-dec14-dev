module

public import P.M09839
public import P.M03453
public import P.M19487
public import P.M67933

@[expose] public section

open scoped NNReal

noncomputable section

namespace w920300.v468098.w137839.w355065

open w883580 w357961 w920300.v468098

theorem w201753 : ∃ c : ℕ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U w683295 US zc : ℝ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S,
      2 ≤ h * Real.exp (k₀ * η) ∧ 3 * w841399 h ≤ ((P : ℕ) : ℝ) * (h * Real.exp (k₀ * η)) ∧
        (∀ μ ∈ w851890 h η k₀, μ ∈ w357961.w560388.v383305 (P : ℕ)) ∧ w021946 β r < (P : ℕ) ∧
        (((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ : ℝ≥0) : ℝ) * (2 * √(w651662.w739605 (P : ℕ) (w021946 β r) sc.n)) ≤
          w648824.v670591 sc 1 := by
  obtain ⟨c, hc⟩ := w920300.v468098.w210008.w066339
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc hN hR P hP
  obtain ⟨hr, ha, h2, w743437, w890221, -, w032394⟩ := hc hN hR P hP
  have hh : 0 < h := hN.h_pos
  have w094430 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have w821099 : 0 < w288658 β r := by
    have := hN.w879364
    unfold w288658
    omega
  have hρ : (0 : ℝ) < (w288658 β r : ℝ) := by exact_mod_cast w821099
  have w437021 : 0 < w841399 h := by
    unfold w841399
    positivity
  refine ⟨h2, ?_, ?_, hr, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 w094430]
  · intro μ hμ
    exact w743437 μ hμ.1 (by linarith [hμ.2, mul_le_mul_of_nonneg_left w890221 hh.le])
  · have ht : ((w714283 h β r : ℝ≥0) : ℝ) = w841399 h * w288658 β r := by
      unfold w714283
      exact Real.coe_toNNReal _ (by positivity)
    have hcoe : (((((3 : ℕ) : ℝ≥0) * w714283 h β r)⁻¹ : ℝ≥0) : ℝ) = (3 * (w841399 h * w288658 β r))⁻¹ := by
      rw [NNReal.coe_inv, NNReal.coe_mul, ht]
      push_cast
      ring
    rw [hcoe]
    have hs : 0 ≤ √(w651662.w739605 (P : ℕ) (w021946 β r) sc.n) := Real.sqrt_nonneg _
    have hcard : (0 : ℝ) ≤ (Fintype.card (w386538 Φ β r) : ℝ) := Nat.cast_nonneg _
    have hpos : 0 < 3 * (w841399 h * w288658 β r) := by positivity
    rw [inv_mul_le_iff₀ hpos]
    nlinarith [mul_nonneg hcard hs]

end w920300.v468098.w137839.w355065
