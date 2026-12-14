module
public import P.M25350
public import P.M74114

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w916805

theorem w441077 (g : w566519) (iA : ℕ) (Q : ℝ) (m : ℕ) (μ : ℝ) :
    w564402 g iA Q m μ = 0 ∨ w564402 g iA Q m μ = 1 := by
  unfold w564402 w566519.w771401
  split_ifs with hm
  · by_cases h : iA + 1 ≤ w054848 g iA Q
    · have key := w883580.w613055.w153794 g h μ
      have hc : ((∑ i ∈ Finset.Ico (iA + 1) (w054848 g iA Q), (g.w158275 i).indicator (1 : ℝ → ℝ≥0) μ : ℝ≥0) : ℝ) =
          (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
            (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
        rw [NNReal.coe_sum, ← key]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : μ ∈ g.w158275 i <;> simp [Set.indicator, hi]
      rcases Set.indicator_eq_zero_or_self (Set.Ioc (g.β * Real.exp (((iA + 1 : ℕ) : ℝ) * g.η))
          (g.β * Real.exp ((w054848 g iA Q : ℝ) * g.η))) (fun _ => (1 : ℝ)) μ with h0 | h1
      · exact Or.inl (NNReal.coe_eq_zero.mp (hc.trans h0))
      · exact Or.inr (NNReal.coe_eq_one.mp (hc.trans h1))
    · left
      rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  · exact Or.inl rfl

end w916805

end w883580.Field.v690086.w993584
