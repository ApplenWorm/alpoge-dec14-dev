module
public import P.M89815

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353.v893965
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {ι : Type} [Fintype ι] {A C : ℕ → ℝ → ℝ≥0} {J : Type}

theorem w190036 (w743437 : MeasurableSet (v383305 p)) {x : ℕ → ℝ → ℝ≥0} (hx : w849085 n x) (j : ℕ) :
    Measurable (w883580.v036057 p (x j)) ∧ ∃ B : ℝ≥0, ∀ μ, w883580.v036057 p (x j) μ ≤ B := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hx
  refine ⟨(hm j).indicator w743437, B, fun μ => ?_⟩
  by_cases hμ : μ ∈ v383305 p
  · simp only [w883580.v036057, Set.indicator_of_mem hμ]
    exact hB j μ
  · simp only [w883580.v036057, Set.indicator_of_notMem hμ]
    exact zero_le

variable {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {E₁ E₂ : w131897 → ZMod (p ^ n)}

end w883580.Cone.w307353.v893965
