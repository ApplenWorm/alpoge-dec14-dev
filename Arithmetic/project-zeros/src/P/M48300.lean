module
public import P.M09698
public import P.M34272
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.Filter.w065548.w384295

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w415365 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w579524 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl w202795 : ℕ) (C : ℕ),
      w991617 C c sc g ε Θ r κ m N ϖ i₀ kl w202795 →
    ∀ (N₁ : ℕ) [NeZero N₁], ∃ R₀ : ℕ, ∀ v : v617641,
      v477383.w790130 (w889322.smul (w364621 v) (w889322.w780036 (w := w) (Γ := w536022 κ m → ZMod N₁) (m : ℝ≥0))) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  refine ⟨0, ?_⟩
  intro c _ w sc g _ ε Θ r κ m N _ ϖ i₀ kl w202795 C w712974 N₁ _
  have w318966 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have hϖ : 0 < (ϖ : ℝ) := by
    rw [w712974.w631386]
    have := g.w751549
    positivity
  set L : ℝ := Real.log (Fintype.card (w536022 κ m → ZMod N₁)) with w842274
  have w262360 : 0 ≤ L := Real.log_natCast_nonneg _
  set σ : ℝ := 1 + L with w978826
  have hσ : 1 ≤ σ := by linarith
  have w472240 : L ≤ σ ^ 2 := by nlinarith
  set δ : ℝ := (sc.T)⁻¹ / (4 * ((m : ℝ) + 1)) with w930953
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]
    have : (sc.T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have w401770 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) := by
    have : 0 ≤ Real.log (σ / δ) := Real.log_nonneg ((one_le_div hδ).mpr (by linarith))
    positivity
  refine ⟨⌈(ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))))⌉₊, fun v => ?_⟩
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  intro X hX
  obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := X) hX.1 hσ hδ hδ₁ ((w340130 hX.1).trans w472240)
  refine ⟨w364621 v • ((m : ℝ≥0) • y), ?_, ?_⟩
  · have h1 := (hy.range.smul (m : ℝ≥0)).smul (w364621 v)
    refine w032032.mono h1 ?_
    rw [NNReal.coe_natCast, le_div_iff₀ hϖ]
    have hc := Nat.le_ceil ((ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))))
    have w786804 : 0 ≤ (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) := mul_nonneg hm0 w401770
    calc ((w364621 v : ℝ≥0) : ℝ) * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ
        ≤ 4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)))) * ϖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right w351557 w786804) hϖ.le
      _ = (ϖ : ℝ) * (4 * ((m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))))) := by ring
      _ ≤ _ := hc
  · show dist (w364621 v • ((m : ℝ≥0) • y)) (w364621 v • ((m : ℝ≥0) • w851296 w.A.tow058570 X)) ≤ (sc.T)⁻¹
    rw [w903466.v039638, w903466.v039638]
    have w708879 : ((m : ℝ≥0) : ℝ) * dist y (w851296 w.A.tow058570 X) ≤ (m : ℝ) * δ := by
      rw [NNReal.coe_natCast]
      exact mul_le_mul_of_nonneg_left w590547 hm0
    have w797405 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
      rw [w930953, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (0 : ℝ) ≤ (sc.T)⁻¹ := by positivity
      nlinarith
    calc ((w364621 v : ℝ≥0) : ℝ) * (((m : ℝ≥0) : ℝ) * dist y (w851296 w.A.tow058570 X))
        ≤ 4 * ((sc.T)⁻¹ / 4) := mul_le_mul w351557 (w708879.trans w797405) (by positivity) (by norm_num)
      _ = (sc.T)⁻¹ := by ring

end w920300.Filter.w065548.w384295
