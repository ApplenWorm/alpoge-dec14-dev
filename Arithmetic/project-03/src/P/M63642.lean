module
public import P.M77800

@[expose] public section

noncomputable section
namespace w387988.w898504.w487144
open Finset Real
open scoped Classical

variable {Ω₁ Ω₂ : Type}

theorem w307315 (μ₁ : w403676 Ω₁) (μ₂ : w403676 Ω₂) (h₁ : μ₁.w249543) (h₂ : μ₂.w249543) (i : Ω₁ → ℝ)
    (j : Ω₂ → ℝ) (hi : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω) (hj : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω)
    (E : Ω₁ × Ω₂ → Prop) :
    ∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt ((μ₁.v227210 μ₂).w987722 E) * ((μ₁.v359787 i + μ₂.v359787 j) / 2) := by
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have w070244 : μ₁.v359787 i = ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 := by
    unfold w403676.v359787
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₁ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hi ω hω h)]
  have w626790 : μ₂.v359787 j = ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 := by
    unfold w403676.v359787
    refine Finset.sum_congr rfl fun ω hω => ?_
    rcases (hw₂ ω).eq_or_lt with h | h
    · rw [← h, zero_mul, zero_mul]
    · rw [max_eq_left (hj ω hω h)]
  have hA : 0 ≤ ∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₁ ω) (le_max_right _ _)
  have hB : 0 ≤ ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (hw₂ ω) (le_max_right _ _)
  have w220495 : ∀ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.v227210 μ₂).w ω * (if E ω then min (i ω.1) (j ω.2) else 0) ≤
      Real.sqrt (if E ω then (μ₁.v227210 μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
    intro ω hω
    obtain ⟨m1, w066881⟩ := Finset.mem_product.mp hω
    have w301582 : (μ₁.v227210 μ₂).w ω = μ₁.w ω.1 * μ₂.w ω.2 := rfl
    by_cases hE : E ω
    · simp only [hE, ↓reduceIte]
      rcases (hw₁ ω.1).eq_or_lt with h1 | h1
      · rw [w301582, ← h1]; simp
      rcases (hw₂ ω.2).eq_or_lt with h2 | h2
      · rw [w301582, ← h2]; simp
      have i0 := hi _ m1 h1
      have w271445 := hj _ w066881 h2
      rw [max_eq_left i0, max_eq_left w271445, w301582, ← Real.sqrt_mul (mul_pos h1 h2).le]
      have w159613 : min (i ω.1) (j ω.2) ^ 2 ≤ i ω.1 * j ω.2 := by
        rw [sq]; exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min i0 w271445) i0
      have hsq : (μ₁.w ω.1 * μ₂.w ω.2 * min (i ω.1) (j ω.2)) ^ 2 ≤
          μ₁.w ω.1 * μ₂.w ω.2 * (μ₁.w ω.1 * i ω.1 * (μ₂.w ω.2 * j ω.2)) := by
        calc _ = (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * min (i ω.1) (j ω.2) ^ 2 := by ring
          _ ≤ (μ₁.w ω.1 * μ₂.w ω.2) ^ 2 * (i ω.1 * j ω.2) := by gcongr
          _ = _ := by ring
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
    · simp [hE]
  have hAB : Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) * ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) ≤
      ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 := by
    rw [show ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2 =
      Real.sqrt ((((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) + ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) / 2) ^ 2)
      from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) -
      ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0)])
  calc _ ≤ ∑ ω ∈ (μ₁.v227210 μ₂).supp, Real.sqrt (if E ω then (μ₁.v227210 μ₂).w ω else 0) *
        Real.sqrt ((μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := Finset.sum_le_sum w220495
    _ ≤ Real.sqrt (∑ ω ∈ (μ₁.v227210 μ₂).supp, if E ω then (μ₁.v227210 μ₂).w ω else 0) *
        Real.sqrt (∑ ω ∈ (μ₁.v227210 μ₂).supp, (μ₁.w ω.1 * max (i ω.1) 0) * (μ₂.w ω.2 * max (j ω.2) 0)) := by
        refine Real.sum_sqrt_mul_sqrt_le _ (fun ω => ?_) (fun ω => ?_)
        · split_ifs
          · exact mul_nonneg (hw₁ _) (hw₂ _)
          · exact le_rfl
        · exact mul_nonneg (mul_nonneg (hw₁ _) (le_max_right _ _)) (mul_nonneg (hw₂ _) (le_max_right _ _))
    _ = Real.sqrt ((μ₁.v227210 μ₂).w987722 E) * Real.sqrt ((∑ ω ∈ μ₁.supp, μ₁.w ω * max (i ω) 0) *
        ∑ ω ∈ μ₂.supp, μ₂.w ω * max (j ω) 0) := by
        congr 2
        · rw [w403676.w987722, Finset.sum_filter]
        · show ∑ ω ∈ μ₁.supp ×ˢ μ₂.supp, _ = _
          rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ _ := by
        rw [w070244, w626790]
        exact mul_le_mul_of_nonneg_left hAB (Real.sqrt_nonneg _)

end w387988.w898504.w487144
