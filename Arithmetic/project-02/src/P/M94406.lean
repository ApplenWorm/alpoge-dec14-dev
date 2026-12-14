import P.M53953

noncomputable section

namespace w439130.v917244.v490110

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

theorem v812981 (δ : FinitePlace F → ℝ) (D : ℝ) (hD : ∀ S : Finset (FinitePlace F), ∑ w ∈ S, δ w ≤ D)
    {β : F} (hβ : β ≠ 0) (k : ℕ) (L : ℝ) (A : InfinitePlace F → ℝ) (B : FinitePlace F → ℝ)
    (hB : (Function.support B).Finite) (hA : ∀ w, A w ≤ L - Real.log (w β))
    (w573568 : ∀ w, B w ≤ -Real.log (w β) + k * δ w) :
    ∑ w : InfinitePlace F, w.mult * A w + ∑ᶠ w, B w ≤ k * D + finrank ℚ F * L := by
  classical
  have hT : (Function.mulSupport fun w : FinitePlace F => w β).Finite := FinitePlace.hasFiniteMulSupport hβ
  set S : Finset (FinitePlace F) := hB.toFinset ∪ hT.toFinset with hS
  have hBS : ∑ᶠ w, B w = ∑ w ∈ S, B w :=
    finsum_eq_sum_of_support_subset _ (by intro w hw; simp [hS, hw])
  have w728137 : (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ w ∈ S, w β = 1 := by
    have hfp : ∏ᶠ w : FinitePlace F, w β = ∏ w ∈ S, w β :=
      finprod_eq_prod_of_mulSupport_subset _ (by intro w hw; simp [hS, hw])
    rw [← hfp]
    exact prod_abs_eq_one hβ
  have hpos : ∀ w : FinitePlace F, w β ≠ 0 := fun w => (FinitePlace.pos_iff.2 hβ).ne'
  have w605780 : ∀ w : InfinitePlace F, w β ≠ 0 := fun w => (w.pos_iff.2 hβ).ne'
  have w463900 : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w β) + ∑ w ∈ S, Real.log (w β) = 0 := by
    have h := congrArg Real.log w728137
    rw [Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (w605780 w))
      (Finset.prod_ne_zero_iff.2 fun w _ => hpos w), Real.log_prod (fun w _ => pow_ne_zero _ (w605780 w)),
      Real.log_prod (fun w _ => hpos w), Real.log_one] at h
    simpa [Real.log_pow] using h
  have hinf : ∑ w : InfinitePlace F, (w.mult : ℝ) * A w ≤
      finrank ℚ F * L - ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w β) := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * A w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * (L - Real.log (w β)) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hA w) (Nat.cast_nonneg _)
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have hfin : ∑ w ∈ S, B w ≤ -∑ w ∈ S, Real.log (w β) + k * D := by
    calc ∑ w ∈ S, B w ≤ ∑ w ∈ S, (-Real.log (w β) + k * δ w) := Finset.sum_le_sum fun w _ => w573568 w
      _ = -∑ w ∈ S, Real.log (w β) + k * ∑ w ∈ S, δ w := by
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      _ ≤ _ := by gcongr; exact hD S
  rw [hBS]
  linarith

end w439130.v917244.v490110
