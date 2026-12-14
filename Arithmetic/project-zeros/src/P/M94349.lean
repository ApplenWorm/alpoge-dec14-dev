module
public import P.M57794
public import P.M69776

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916.w798341

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w341204 {k : ℕ} (z : Fin k → h.W.M.F) (b : ℕ) :
    (w322504.w553964 (v515891 h (w278077 h z (2 * b)) (2 * b)) -
        w322504.w553964 (v515891 h (w278077 h z (2 * b)) (2 * b) ⊓ v515891 h (w278077 h z b) (2 * b))) +
      (w322504.w553964 (v515891 h (w278077 h z b) (2 * b)) -
        w322504.w553964 (v515891 h (w278077 h z (2 * b)) (2 * b) ⊓ v515891 h (w278077 h z b) (2 * b))) ≤
      ∑ v, ∑ a ∈ Finset.Ioc b (2 * b),
        (w322504.w553964 ((z v).step (a : ℝ)) + 1 - w322504.w553964 ((z v).step (1 - (a : ℝ)))) := by
  apply le_of_eq
  rw [show v515891 h (w278077 h z (2 * b)) (2 * b) ⊓ v515891 h (w278077 h z b) (2 * b) =
      w904492.w264436 (fun p : Fin k × Fin (2 * (2 * b)) =>
        ((z p.1).v311397 ((2 * b : ℕ) : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ)) ⊓
          ((z p.1).v311397 (b : ℝ≥0)).step (((2 * b : ℕ) : ℝ) - ((p.2 : ℕ) : ℝ))) from w904492.w139815 _ _]
  simp only [v515891, w278077, w904492.w918782]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun v _ => w822654 h (z v) b

end w920300.v493898.w704916.w798341
