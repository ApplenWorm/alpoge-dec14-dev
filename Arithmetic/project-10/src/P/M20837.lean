module
public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w104137 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)

private lemma w626976 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (Padic.nonarchimedean a b).trans (max_le ha hb)

private lemma w361364 {u : ℚ_[p]} (hu : ‖u‖ = 1) (k : ℕ) (z : ℚ_[p]) :
    ‖u ^ k * z‖ = ‖z‖ := by
  rw [norm_mul, norm_pow, hu, one_pow, one_mul]

private lemma w160885 (u : ℤ_[p]ˣ) : ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1 := by
  rw [← PadicInt.norm_def]
  exact PadicInt.norm_units u

private lemma w370725 (u : ℤ_[p]ˣ) :
    (((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p])⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]

private lemma w990026 {u r s x A B : ℚ_[p]} (hu : ‖u‖ = 1) (hr : ‖r‖ ≤ 1)
    (hs : ‖s‖ ≤ 1) :
    (‖x‖ ≤ 1 ∧ ‖A‖ < 1 ∧ ‖B‖ < 1) ↔
      (‖u ^ 2 * x + r‖ ≤ 1 ∧ ‖u ^ 3 * A‖ < 1 ∧ ‖u ^ 4 * B - s * (u ^ 3 * A)‖ < 1) := by
  have hx := w361364 hu 2 x
  have hA := w361364 hu 3 A
  have hB := w361364 hu 4 B
  have hr' : ‖-r‖ ≤ 1 := by rwa [norm_neg]
  refine and_congr ⟨fun h ↦ w626976 (hx.trans_le h) hr, fun h ↦ ?_⟩ ?_
  · rw [← hx, show u ^ 2 * x = u ^ 2 * x + r + -r by ring]
    exact w626976 h hr'
  rw [hA]
  refine and_congr_right fun hA1 ↦ ?_
  have hsA : ‖s * (u ^ 3 * A)‖ < 1 := by
    rw [norm_mul, hA]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt hA1
  have w901043 : ‖-(s * (u ^ 3 * A))‖ < 1 := by rwa [norm_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [sub_eq_add_neg]
    exact w104137 (hB.trans_lt h) w901043
  · rw [← hB, show u ^ 4 * B = u ^ 4 * B - s * (u ^ 3 * A) + s * (u ^ 3 * A) by ring]
    exact w104137 h hsA

theorem w171671 : w636956 := by
  intro p _ W C x y X Y hX hY
  set u : ℚ_[p] := ((C.u : ℤ_[p]) : ℚ_[p])
  have hu : ‖u‖ = 1 := w160885 C.u
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (hu ▸ one_ne_zero)
  have hnorm (z : ℤ_[p]) : ‖(z : ℚ_[p])‖ ≤ 1 := by
    rw [← PadicInt.norm_def]
    exact PadicInt.norm_le_one z
  have h2 : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := PadicInt.coe_natCast 2
  have h3 : ((3 : ℤ_[p]) : ℚ_[p]) = 3 := PadicInt.coe_natCast 3
  have hF : Y ^ 2 + W.a₁ * X * Y + W.a₃ * Y - (X ^ 3 + W.a₂ * X ^ 2 + W.a₄ * X + W.a₆) =
      u ^ 6 * (y ^ 2 + ((C • W).a₁ : ℚ_[p]) * x * y + ((C • W).a₃ : ℚ_[p]) * y -
        (x ^ 3 + ((C • W).a₂ : ℚ_[p]) * x ^ 2 + ((C • W).a₄ : ℚ_[p]) * x + (C • W).a₆)) := by
    simp only [hX, hY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, variableChange_a₆]
    push_cast
    simp only [w370725, h2, h3]
    field_simp
    ring
  have w298432 : 2 * Y + W.a₁ * X + W.a₃ =
      u ^ 3 * (2 * y + ((C • W).a₁ : ℚ_[p]) * x + (C • W).a₃) := by
    simp only [hX, hY, variableChange_a₁, variableChange_a₃]
    push_cast
    simp only [w370725, h2]
    field_simp
    ring
  have w644548 : W.a₁ * Y - (3 * X ^ 2 + 2 * W.a₂ * X + W.a₄) =
      u ^ 4 * (((C • W).a₁ : ℚ_[p]) * y - (3 * x ^ 2 + 2 * ((C • W).a₂ : ℚ_[p]) * x + (C • W).a₄)) -
        C.s * (u ^ 3 * (2 * y + ((C • W).a₁ : ℚ_[p]) * x + (C • W).a₃)) := by
    simp only [hX, hY, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄]
    push_cast
    simp only [w370725, h2, h3]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · simp only [Affine.equation_iff', baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆,
      PadicInt.algebraMap_apply]
    rw [hF, mul_eq_zero, or_iff_right (pow_ne_zero 6 hu0)]
  · unfold w432404
    rw [w298432, w644548, hX]
    exact w990026 hu (hnorm _) (hnorm _)

end w387988
