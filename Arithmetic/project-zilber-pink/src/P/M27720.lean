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
  Real.sq_sqrt (Finset.expect_nonneg fun i _ => sq_nonneg (f i))

theorem w261788 {f : ι → ℝ} {A : ℝ} (hA : 0 ≤ A) (h : (𝔼 i, f i ^ 2) ≤ A ^ 2) : w369695 f ≤ A :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hA)

theorem w713443 {f g : ι → ℝ} (h₀ : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ g i) : w369695 f ≤ w369695 g :=
  w261788 (w555682 g) <| (w003482 g).symm ▸
    Finset.expect_le_expect fun i _ => pow_le_pow_left₀ (h₀ i) (h i) 2

theorem w332280 [Nonempty ι] {c : ℝ} (hc : 0 ≤ c) : w369695 (fun _ : ι => c) = c := by
  rw [w369695, Fintype.expect_const, Real.sqrt_sq hc]

theorem w758403 {c : ℝ} (hc : 0 ≤ c) (f : ι → ℝ) : w369695 (fun i => c * f i) = c * w369695 f := by
  simp_rw [w369695, mul_pow, ← Finset.mul_expect, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem w287493 (f g : ι → ℝ) : w369695 (fun i => f i + g i) ≤ w369695 f + w369695 g := by
  refine w261788 (add_nonneg (w555682 f) (w555682 g)) ?_
  have hc : 𝔼 i, f i * g i ≤ w369695 f * w369695 g :=
    (le_abs_self _).trans <| (Real.abs_le_sqrt (Finset.expect_mul_sq_le_sq_mul_sq _ f g)).trans_eq
      (Real.sqrt_mul (Finset.expect_nonneg fun i _ => sq_nonneg (f i)) _)
  rw [add_sq, w003482, w003482]
  simp_rw [add_sq, Finset.expect_add_distrib, mul_assoc, ← Finset.mul_expect]
  linarith

theorem w977491 [Nonempty ι] {f g e : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ g i + (c + e i)) : w369695 f ≤ w369695 g + (c + w369695 e) := by
  have := w287493 (fun _ : ι => c) e
  rw [w332280 hc] at this
  exact (w713443 h₀ h).trans ((w287493 g _).trans (add_le_add_right this _))

end w357961.w080701.w565168
