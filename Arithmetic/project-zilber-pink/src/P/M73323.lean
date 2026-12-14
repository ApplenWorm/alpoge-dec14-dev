module
public import P.M37276

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime]

theorem w714753 (γ γ' : ℝ → ℝ≥0) : w025060 p γ γ' = w025060 p γ' γ := by
  unfold w025060
  congr 1
  funext μ
  ring

theorem w054942 (δ γ : ℝ → ℝ≥0) (t : ℝ≥0) : w025060 p δ (t • γ) = t * w025060 p δ γ := by
  unfold w025060
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem w620427 (δ : ℝ → ℝ≥0) : w025060 p δ 0 = 0 := by
  unfold w025060
  simp

theorem w093637 {κ : Type} (t : Finset κ) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, w485894 p (f q)) :
    w485894 p (∑ q ∈ t, f q) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact w485894.const (p := p) 0
  | insert q t hq ih =>
    rw [Finset.sum_insert hq]
    exact (hf q (Finset.mem_insert_self q t)).add (ih fun r hr => hf r (Finset.mem_insert_of_mem hr))

theorem w850928 {κ : Type} (t : Finset κ) (w : κ → ℝ≥0) (f : κ → ℝ → ℝ≥0) (hf : ∀ q ∈ t, w485894 p (f q))
    {δ : ℝ → ℝ≥0} (hδ : w485894 p δ) :
    w025060 p δ (∑ q ∈ t, w q • f q) = ∑ q ∈ t, (w q : ℝ) * w025060 p δ (f q) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using w620427 (p := p) δ
  | insert q t hq ih =>
    rw [Finset.sum_insert hq, Finset.sum_insert hq]
    have hq' := hf q (Finset.mem_insert_self q t)
    have ht : ∀ r ∈ t, w485894 p (f r) := fun r hr => hf r (Finset.mem_insert_of_mem hr)
    rw [w298957 (hq'.smul (w q)) (w093637 t _ fun r hr => (ht r hr).smul (w r)) hδ, w054942,
      ih ht]

end w883580.Cone.w885806
