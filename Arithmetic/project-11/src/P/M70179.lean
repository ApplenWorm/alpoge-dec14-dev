import P.M39105
import P.M45223

noncomputable section
namespace w403962.w578840
open w439130 w439130.w845435
open NumberField Polynomial IntermediateField Module WithZero w439130.D

private theorem w855320 {Ω : Type} [Field Ω] [Algebra w340002 Ω]
    (D : Derivation w340002 Ω Ω) {z : Ω}
    (hz : z ≠ 0) (hD : D z = 1) (n : ℤ) : z * D (z ^ n) = n * z ^ n := by
  rw [Derivation.leibniz_zpow, hD, zpow_sub_one₀ hz]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  field_simp

private theorem w979038 {Ω : Type} [Field Ω] [Algebra w340002 Ω] (D : Derivation w340002 Ω Ω) {z : Ω}
    (hz : z ≠ 0)
    (hD : D z = 1) (a b : Ω) (m n : ℤ) :
    (m : Ω) * (a * z ^ m) * D (b * z ^ n) - n * (b * z ^ n) * D (a * z ^ m) =
      z ^ m * z ^ n * (m * a * D b - n * b * D a) := by
  have h1 := w855320 D hz hD n
  have h2 := w855320 D hz hD m
  apply mul_left_cancel₀ hz
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination (↑m * a * z ^ m * b) * h1 - (↑n * b * z ^ n * a) * h2

theorem w389273 : w626652 := by
  intro Ω _ _ C v b e j w w573381 hw
  have : w563048.V.w523590 w340002 Ω := ⟨⟨C.t, C.transcendental, C.finite⟩⟩
  let P : w563048.V.v921748 w340002 Ω := v
  have w403388 : ∀ f, P.1 f = v.1 f := fun _ => rfl
  set z := P.u
  set D := w403962.v882245.w093574 w340002 z
  have hzs := w403962.v882245.w847504 P
  have hDz : D z = 1 := w403962.v882245.w853243 hzs
  have w333658 : z ≠ 0 := P.w622521.2.2
  have w483633 : v.1 z = exp (-1 : ℤ) := P.w622521.1
  have w869018 : ∀ n : ℤ, v.1 (z ^ n) = exp (-n) := fun n => by
    rw [map_zpow₀, w483633, ← exp_zsmul, smul_eq_mul, mul_neg, mul_one]
  set x := C.t - algebraMap w340002 Ω b with w366543
  set c := C.d z
  have w742565 : ∀ f, C.d f = c * D f := fun f => by
    conv_lhs => rw [w403962.v882245.w980338 hzs C.d]
    rfl
  have w252782 : D x = D C.t := by
    rw [w366543, map_sub, Derivation.map_algebraMap, sub_zero]
  have hc : c * D x = 1 := by rw [w252782, ← w742565, C.w503969]
  have hvx : v.1 x = exp (-(e : ℤ)) := w573381.2
  have hx0 : x ≠ 0 := fun h => by
    rw [h, map_zero] at hvx
    exact exp_ne_zero hvx.symm
  have w716336 : P.v121985 x = e := by
    rw [w563048.V.v921748.v121985, w403388, hvx, log_exp, neg_neg]
  have hn : ((P.v121985 x : ℤ) : w340002) ≠ 0 := by
    rw [w716336]; exact_mod_cast w573381.1.ne'
  obtain ⟨w831072, w636969⟩ := w403962.v882245.w603569 P hx0 hn
  have w373037 : v.1 (D x) = exp (1 - e : ℤ) := by
    rw [← w403388, P.w719894 w831072, w636969, w716336, neg_sub]
  obtain ⟨w₁, w434985, hww⟩ : ∃ w₁, v.1 w₁ = 1 ∧ w = w₁ * z ^ j := by
    refine ⟨w * z ^ (-j), ?_, ?_⟩
    · rw [map_mul, hw, w869018, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨x₁, w082573, hxx⟩ : ∃ x₁, v.1 x₁ = 1 ∧ x = x₁ * z ^ (e : ℤ) := by
    refine ⟨x * z ^ (-(e : ℤ)), ?_, ?_⟩
    · rw [map_mul, hvx, w869018, neg_neg, ← exp_add, neg_add_cancel, exp_zero]
    · rw [mul_assoc, ← zpow_add₀ w333658, neg_add_cancel, zpow_zero, mul_one]
  have w243789 : v.1 (D w₁) ≤ 1 := w403962.v882245.w182509 P w434985.le
  have w317001 : v.1 (D x₁) ≤ 1 := w403962.v882245.w182509 P w082573.le
  set E := (e : Ω) * x * D w - j * w * D x with w903910
  have hE : E = z ^ (e : ℤ) * z ^ j * ((e : Ω) * x₁ * D w₁ - j * w₁ * D x₁) := by
    have := w979038 D w333658 hDz x₁ w₁ (e : ℤ) j
    rw [Int.cast_natCast] at this
    rw [w903910, hww, hxx, this]

  have w357609 : v.1 E ≤ exp (-(e : ℤ) - j) := by
    rw [hE, map_mul, map_mul, w869018, w869018, ← exp_add, show -(e : ℤ) + -j = -(e : ℤ) - j by ring]
    refine mul_le_of_le_one_right' ((v.1.map_sub _ _).trans (max_le ?_ ?_))
    · rw [map_mul, map_mul, w082573, mul_one, ← map_natCast (algebraMap w340002 Ω)]
      exact mul_le_one' (w563048.V.w425345 P _) w243789
    · rw [map_mul, map_mul, w434985, mul_one, ← map_intCast (algebraMap w340002 Ω)]
      exact mul_le_one' (w563048.V.w425345 P _) w317001
  have hgoal : ((e : Ω) * x * C.d w - j * w) * D x = E := by
    rw [w742565, w903910]
    linear_combination (↑e * x * D w) * hc
  have w728137 : v.1 ((e : Ω) * x * C.d w - j * w) * exp (1 - e : ℤ) ≤ exp (-(e : ℤ) - j) := by
    rw [← w373037, ← map_mul, hgoal]
    exact w357609
  refine lt_of_lt_of_eq ?_ hw.symm
  by_contra hlt
  have := (mul_le_mul' (not_lt.1 hlt) (le_refl (exp (1 - e : ℤ)))).trans w728137
  rw [← exp_add, exp_le_exp] at this
  omega

end w403962.w578840
