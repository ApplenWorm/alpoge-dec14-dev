module
public import P.M05742
public import P.M41928
public import P.M44948
public import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w522921
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)

theorem w980293 {r n : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : w920300.w047857.w228431 n c) {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ v383305 p) (l : Fin (r + 1)) : w883580.w849085 n (w920300.w047857.w908345 c U l) := by
  have hg : ∀ μ, w868153 U μ ≤ (p : ℝ≥0) := by
    intro μ
    unfold w868153
    by_cases h : μ ∈ U
    · rw [Set.indicator_of_mem h, ← NNReal.coe_le_coe, Real.coe_toNNReal']
      exact max_le (hUI h).2.le (by simp)
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have hmeas : Measurable (w868153 U) := measurable_real_toNNReal.indicator hU.measurableSet
  refine ⟨fun j => hmeas.const_smul (c l j), ⟨c l 0 * (p : ℝ≥0), fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · simp only [w920300.w047857.w908345, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul' (hc.1 l (Nat.zero_le j)) (hg μ)
  · simp only [w920300.w047857.w908345, Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc.1 l (Nat.le_succ j)) (by positivity)
  · funext μ
    simp [w920300.w047857.w908345, hc.2 l j hj]

theorem w143276 (n : ℕ) : w883580.Cone.v296260 p n (fun _ _ => 0) = 0 := by
  simp [w883580.Cone.v296260, w883580.v036057, w254600]

end w920300.w047857.w522921
