module
public import P.M37276

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806

variable {p : ℕ} [Fact p.Prime] (N : Finset (OnePoint (ZMod p)))

theorem w321471 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ)
    (hk : 3 ≤ N.card) :
    (N.card : ℝ) * w441589 N d m μ ≤ (N.card - 2) * ∑ v ∈ N, (d v m μ : ℝ) := by
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  set X : ℝ := (∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ)) - 2 * μ with hX
  have hg : (w441589 N d m μ : ℝ) = max X 0 := by
    simp only [w441589, Real.coe_toNNReal', hX]
  rw [hg]
  rcases le_total X 0 with h | h
  · rw [max_eq_right h]
    nlinarith
  · rw [max_eq_left h]
    have h1 : X ≤ (∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ v ∈ N, (d v m μ : ℝ) :=
        Finset.sum_le_sum fun v _ => by
          have := min_le_left (d v m μ : ℝ) μ
          linarith
      linarith
    have h2 : X ≤ (N.card - 2) * μ := by
      have : ∑ v ∈ N, (2 * min (d v m μ : ℝ) μ - d v m μ) ≤ ∑ _v ∈ N, μ :=
        Finset.sum_le_sum fun v _ => by
          rcases le_total (d v m μ : ℝ) μ with h' | h'
          · rw [min_eq_left h']
            linarith
          · rw [min_eq_right h']
            linarith
      rw [Finset.sum_const, nsmul_eq_mul] at this
      linarith
    have h3 : (N.card - 2 : ℝ) * X ≤ (N.card - 2) * ((∑ v ∈ N, (d v m μ : ℝ)) - 2 * μ) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    nlinarith

theorem w433824 (d : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (m : ℕ) {μ : ℝ} (hμ : 0 < μ) (hk : 3 ≤ N.card) :
    (w441589 N d m μ : ℝ) ≤ ∑ v ∈ N, (d v m μ : ℝ) := by
  have h := w321471 N d m hμ hk
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have hD : 0 ≤ ∑ v ∈ N, (d v m μ : ℝ) := Finset.sum_nonneg fun v _ => NNReal.coe_nonneg _
  have hg : 0 ≤ (w441589 N d m μ : ℝ) := NNReal.coe_nonneg _
  nlinarith

theorem w761982 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {μ : ℝ}
    (hac : ∀ v j, c v j μ ≤ a v j μ ∧ a v (j + 1) μ ≤ c v j μ) (j : ℕ) :
    (∑ v ∈ N, ((a v j μ : ℝ) - c v j μ)) + ∑ v ∈ N, ((a v (j + 1) μ : ℝ) - c v (j + 1) μ) ≤
      (∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - ∑ v ∈ N, ((a v (j + 1) μ : ℝ) + c v (j + 1) μ) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h := (hac v j).2
  have h' : (a v (j + 1) μ : ℝ) ≤ c v j μ := by exact_mod_cast h
  linarith

end w883580.Cone.w885806
