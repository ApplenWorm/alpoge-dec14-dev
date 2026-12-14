module
public import P.M55143

@[expose] public section

namespace w387988.v622112

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem w903213.w061082 (w513829 : w903213 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : α * J = J * α) :
    ∃ x y : ZMod p, α = x • 1 + y • J := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (w903213.w225021 w513829)
  have hd : J 1 1 = -J 0 0 := by
    have := w513829.1
    rw [trace_fin_two] at this
    linear_combination this
  have w614099 := congrFun (congrFun h 0) 0
  have w704676 := congrFun (congrFun h 0) 1
  simp only [mul_apply, Fin.sum_univ_two, hd] at w614099 w704676
  refine ⟨α 0 0 - J 0 0 * α 0 1 / J 0 1, α 0 1 / J 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hd] <;> field_simp
  · ring
  · linear_combination -w614099
  · linear_combination -w704676

theorem w903213.w200710 (w513829 : w903213 J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : α.trace = 0 ∧ (α * J).trace = 0 := by
  have hb : J 0 1 ≠ 0 := left_ne_zero_of_mul (w903213.w225021 w513829)
  have hd : J 1 1 = -J 0 0 := by
    have := w513829.1
    rw [trace_fin_two] at this
    linear_combination this
  have h' : α * J + J * α = 0 := by rw [h, neg_add_cancel]
  have w614099 := congrFun (congrFun h' 0) 0
  have w704676 := congrFun (congrFun h' 0) 1
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_apply, Fin.sum_univ_two, hd] at w614099 w704676
  have ht : α 0 0 + α 1 1 = 0 := by
    have : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination w704676
    exact (mul_eq_zero.mp this).resolve_left hb
  refine ⟨by rw [trace_fin_two]; exact ht, ?_⟩
  rw [trace_fin_two]
  simp only [mul_apply, Fin.sum_univ_two, hd]
  linear_combination w614099 - J 0 0 * ht

end w387988.v622112
