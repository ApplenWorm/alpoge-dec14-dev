module

public import P.M84332

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701.w565168
open w903466

variable {ι : Type} [Fintype ι]

def w369695 (f : ι → ℝ) : ℝ := √(𝔼 i, f i ^ 2)

theorem w555682 (f : ι → ℝ) : 0 ≤ w369695 f := Real.sqrt_nonneg _

theorem w003482 (f : ι → ℝ) : w369695 f ^ 2 = 𝔼 i, f i ^ 2 :=
  Real.sq_sqrt (Finset.expect_nonneg fun _ _ => sq_nonneg _)

theorem w261788 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : w369695 f ≤ A :=
  Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem w713443 {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : w369695 f ≤ w369695 g :=
  Real.sqrt_le_sqrt (Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2)

theorem w332280 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : w369695 (fun _ : ι => c) = c := by
  rw [w369695, Fintype.expect_const, Real.sqrt_sq hc]

theorem w758403 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : w369695 (fun i => c * f i) = c * w369695 f := by
  simp only [w369695, mul_pow, ← Finset.mul_expect]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem w287493 (f g : ι → ℝ) : w369695 (fun i => f i + g i) ≤ w369695 f + w369695 g := by
  refine w261788 (add_nonneg (w555682 f) (w555682 g)) ?_
  have cs : (𝔼 i, f i * g i) ≤ w369695 f * w369695 g := by
    refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (w555682 f) (w555682 g))).2
    rw [mul_pow, w003482, w003482]
    exact Finset.expect_mul_sq_le_sq_mul_sq _ f g
  simp only [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect, w003482]
  linarith

theorem w977491 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : w369695 f ≤ w369695 g + (c + w369695 e) :=
  calc w369695 f ≤ w369695 fun i => g i + (c + e i) := w713443 h₀ h
    _ ≤ w369695 g + w369695 fun i => c + e i := w287493 _ _
    _ ≤ w369695 g + (w369695 (fun _ : ι => c) + w369695 e) := by gcongr; exact w287493 _ _
    _ = w369695 g + (c + w369695 e) := by rw [w332280 hc]

end w357961.w080701.w565168
