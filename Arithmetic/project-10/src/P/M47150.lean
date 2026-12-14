module

public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w428359 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private theorem w914966 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private theorem w104137 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem w559984 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact w104137 ha (by rwa [norm_neg])

private theorem w626976 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem v728721 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

private theorem w188056 (W : WeierstrassCurve ℚ_[p]) {x y : ℚ_[p]}
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (w207071 : ‖W.b₄‖ < 1)
    (w788767 : ‖W.b₆‖ < 1) (w960011 : ‖W.b₈‖ < 1) (heq : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1)
    (hA : ‖2 * y + W.a₁ * x + W.a₃‖ < 1)
    (hB : ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1) : ‖x‖ < 1 := by
  rw [Affine.equation_iff] at heq
  set A := 2 * y + W.a₁ * x + W.a₃
  set B := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  have w951793 : ‖2 * x‖ ≤ 1 := w914966 (by exact_mod_cast v728721 2) hx
  have w480935 : ‖3 * x‖ ≤ 1 := w914966 (by exact_mod_cast v728721 3) hx
  have w623877 : ‖x ^ 2 * (W.b₂ + 4 * x)‖ < 1 := by
    have e : x ^ 2 * (W.b₂ + 4 * x) = A * A - 2 * x * W.b₄ - W.b₆ := by
      simp only [A, b₂, b₄, b₆]; linear_combination (-4) * heq
    rw [e]
    exact w559984 (w559984 (w428359 hA.le hA) (w428359 w951793 w207071))
      w788767
  have w522194 : ‖x ^ 3 * (W.b₂ + 3 * x)‖ < 1 := by
    have e : x ^ 3 * (W.b₂ + 3 * x) = W.a₁ * A * B - B * B + (W.a₂ + 3 * x) * A * A - W.b₈ -
        3 * x * W.b₆ - 3 * x * x * W.b₄ := by
      simp only [A, B, b₂, b₄, b₆, b₈]
      linear_combination (-(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x)) * heq
    rw [e]
    have w115300 := w914966 h₁ hA.le
    have w115328 := w914966 (w626976 h₂ w480935) hA.le
    exact w559984 (w559984 (w559984 (w104137
      (w559984 (w428359 w115300 hB) (w428359 hB.le hB))
      (w428359 w115328 hA)) w960011) (w428359 w480935 w788767))
      (w428359 (w914966 w480935 hx) w207071)
  by_contra hlt
  have hx₁ : ‖x‖ = 1 := le_antisymm hx (not_lt.1 hlt)
  rw [norm_mul, norm_pow, hx₁, one_pow, one_mul] at w623877 w522194
  have hdiff : x = W.b₂ + 4 * x - (W.b₂ + 3 * x) := by ring
  exact hlt (hdiff ▸ w559984 w623877 w522194)

theorem w701484 : w477561 := by
  intro p _ W x y hW heq ⟨hx, hA, hB⟩
  obtain ⟨-, h₄, h₆, h₈, -⟩ := hW
  have hcoe (z : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] z = z := PadicInt.algebraMap_apply z
  refine w188056 _ ?_ ?_ ?_ ?_ ?_ heq hx ?_ ?_ <;>
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_b₄, map_b₆, map_b₈,
      hcoe, ← PadicInt.norm_def, PadicInt.norm_le_one, PadicInt.norm_lt_one_iff_dvd] at *
  exacts [h₈.trans h₄, h₈.trans h₆, h₈, hA, hB]

end w387988
