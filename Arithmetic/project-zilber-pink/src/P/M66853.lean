module
public import P.M73159
public import P.M47972
public import P.M30268
import P.M11882

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open scoped NNReal BigOperators
namespace w883580.Field.v690086
open w357961 w357961.w080701 w357961.w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w642323 {h : v166225 L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (w381257 s p).v463997 = ∑ i ∈ s, (p i).v463997 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).v463997 = (l.map w560912.v463997).sum := by
    intro l
    induction l with
    | nil => simpa using w560912.w745794
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, w560912.w115079, ih]
  unfold w381257
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem w573395 {h : v166225 L} {y : h.W.M.F} (hm : y.v463997 = 0) : y.w219048 = y := by
  have h1 : dist y.w219048 y = |y.v463997| := by
    rw [dist_comm]
    exact w075803.w352097.w979750 (by rw [w322504.w948958]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem w163679 {h : v166225 L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, w131897 → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (w883580.w392675 h.W Z t).v463997 = 0 := by
  unfold w883580.w392675
  rw [w642323]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [w560912.w064075, w883580.w538099 h.W (hL j), mul_zero]

end w883580.Field.v690086
