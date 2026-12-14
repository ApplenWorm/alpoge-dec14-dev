module

public import P.M79877
import P.M91504
import P.M95856
import P.M42036
import P.M15119

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300.w017958.w749678

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w710782

open Classical

theorem w728183 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) (μ : ℝ) :
    (E.v500975 (w541013.w637528 τ j f) τ' d μ : ℝ) =
      if τ' = τ ∧ d < f ∧ j < E.w646443 then (E.w317654 j).indicator (1 : ℝ → ℝ) μ else 0 := by
  have h : ∀ j' : ℕ, (if d < w541013.w637528 τ j f τ' j' then (E.w317654 j').indicator (1 : ℝ → ℝ≥0) μ
      else 0) = if j' = j then (if τ' = τ ∧ d < f then (E.w317654 j).indicator (1 : ℝ → ℝ≥0) μ else 0)
      else 0 := by
    intro j'
    by_cases hj : j' = j
    · subst hj
      by_cases hτ : τ' = τ <;> simp [w541013.w637528, hτ]
    · simp [w541013.w637528, hj]
  simp only [w541013.v500975]
  rw [Finset.sum_congr rfl fun j' _ => h j']
  simp only [Finset.sum_ite_eq', Finset.mem_range]
  by_cases hμ : μ ∈ E.w317654 j <;> by_cases hτ : τ' = τ <;> by_cases hd : d < f <;>
    by_cases hj : j < E.w646443 <;> simp [hμ, hτ, hd, hj]

theorem w980060 (E : w541013 L) : 0 ≤ E.w348346 := by
  have h2 : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.w477225
  show 0 ≤ ((E.N₁ : ℝ) - 1) * E.g.η
  exact mul_nonneg (by linarith) E.g.w890138.le

theorem w910944 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (τ' : L ≃ₐ[ℚ] L) (d : ℕ) :
    ∫ μ in Set.Ioi (0 : ℝ), (E.v500975 (w541013.w637528 τ j f) τ' d μ : ℝ) *
        E.v500975 (w541013.w637528 τ j f) τ' d μ / μ =
      if τ' = τ ∧ d < f ∧ j < E.w646443 then E.w348346 else 0 := by
  simp_rw [w728183]
  by_cases h : τ' = τ ∧ d < f ∧ j < E.w646443
  · simp only [if_pos h]
    have hlo : 0 < E.w368455 j := mul_pos E.g.w751549 (Real.exp_pos _)
    have e : (fun μ : ℝ => (E.w317654 j).indicator (1 : ℝ → ℝ) μ * (E.w317654 j).indicator 1 μ / μ) =
        fun μ => (Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346)).indicator (1 : ℝ → ℝ) μ * 1 / μ := by
      funext μ
      rw [w716291.w845413 E j]
      by_cases hμ : μ ∈ Set.Ioc (E.w368455 j) (E.w368455 j * Real.exp E.w348346) <;> simp [hμ]
    rw [e, w716291.w598924 hlo
      (le_mul_of_one_le_right hlo.le (Real.one_le_exp (w980060 E))),
      mul_div_cancel_left₀ _ hlo.ne', Real.log_exp]
  · simp only [if_neg h, mul_zero, zero_div, integral_zero]

theorem w762565 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) (j f m : ℕ) :
    w979548 m (E.v500975 (w541013.w637528 τ j f)) (E.v500975 (w541013.w637528 τ j f)) ≤
      f * ((E.N₁ : ℝ) * E.g.η) := by
  have hlen := w980060 E
  unfold w979548 w081091
  simp_rw [w910944]
  have w220495 : ∀ (τ' : L ≃ₐ[ℚ] L) (d : ℕ), (if τ' = τ ∧ d < f ∧ j < E.w646443 then E.w348346 else 0) ≤
      if τ' = τ then E.w348346 * (if (d : ℝ) < f then 1 else 0) else 0 := by
    intro τ' d
    by_cases hτ : τ' = τ <;> by_cases hd : d < f <;> by_cases hj : j < E.w646443 <;> simp [hτ, hd, hj, hlen]
  have w513829 : E.w348346 ≤ E.N₁ * E.g.η := by
    show ((E.N₁ : ℝ) - 1) * E.g.η ≤ E.N₁ * E.g.η
    exact mul_le_mul_of_nonneg_right (by linarith) E.g.w890138.le
  calc ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ ∧ d < f ∧ j < E.w646443 then E.w348346 else 0)
      ≤ ∑ τ', ∑ d ∈ Finset.range m, (if τ' = τ then E.w348346 * (if (d : ℝ) < f then 1 else 0) else 0) :=
        Finset.sum_le_sum fun τ' _ => Finset.sum_le_sum fun d _ => w220495 τ' d
    _ = E.w348346 * ∑ d ∈ Finset.range m, (if (d : ℝ) < f then (1 : ℝ) else 0) := by
        rw [Finset.sum_eq_single τ (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ τ) h)]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun d _ => if_pos rfl
    _ ≤ E.w348346 * f := mul_le_mul_of_nonneg_left (w716291.w016050 m f) hlen
    _ ≤ f * ((E.N₁ : ℝ) * E.g.η) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left w513829 (Nat.cast_nonneg _)

end w710782

theorem w715390 : ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m q : ℕ) [NeZero q] (τ : L ≃ₐ[ℚ] L) (j f : ℕ) (X : w131897 → w778835 E.w.D q),
      E.w323743 m (E.v500975 (w541013.w637528 τ j f)) q → w369767 X →
      w225675 (E.ℛ.w293067 (E.v500975 (w541013.w637528 τ j f)) q X) ^ 2 ≤
        f * ((E.N₁ : ℝ) * E.g.η) + (E.sc.T ^ 2)⁻¹ := by
  refine ⟨4, ?_⟩
  intro E hE m q _ τ j f X hF hX
  have w148024 : 4 ≤ E.w229224 := hE.1
  have w009678 : 2 ≤ E.w229224 := by omega
  have w630299 : w733139 E.w E.sc E.w229224 E.B m (E.v500975 (w541013.w637528 τ j f)) :=
    ⟨hF.1, hF.2.1, E.g, E.w654594, E.w989337, hF.2.2.2.1⟩
  have h1 := w920300.v476373.w169249 E.ℛ (by omega) w009678 w630299 w630299 hF.2.2.2.2 hX
  rw [w903466.w206583] at h1
  have w860464 := (abs_le.mp h1).2
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w944431 : 0 < E.sc.T ^ 2 := pow_pos (by linarith) 2
  have w251178 : E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 2)⁻¹ := by
    have he : E.sc.e ≤ (E.sc.T ^ E.w229224)⁻¹ := E.w654594.1.1.1
    have hp : E.sc.T ^ 4 ≤ E.sc.T ^ E.w229224 := pow_le_pow_right₀ w857782 w148024
    have h4 : E.sc.e ≤ (E.sc.T ^ 4)⁻¹ := he.trans (inv_anti₀ (pow_pos (by linarith) 4) hp)
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ 4)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right h4 w944431.le
      _ = (E.sc.T ^ 2)⁻¹ := by
          rw [show E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 by ring, mul_inv, mul_assoc, inv_mul_cancel₀ w944431.ne',
            mul_one]
  have hg := w710782.w762565 E τ j f m
  linarith

end w920300.w017958.w749678

end
