module
public import P.M92196

public section

namespace w387988

open WeierstrassCurve Affine

variable {K : Type*} [Field K] (W : WeierstrassCurve K) (C : VariableChange K)

private def w950466 (x : K) : K :=
  (C.u : K) ^ 2 * x + C.r

private def w619308 (x y : K) : K :=
  (C.u : K) ^ 3 * y + (C.u : K) ^ 2 * C.s * x + C.t

private lemma w527801 {x₁ x₂ : K} : w950466 C x₁ = w950466 C x₂ ↔ x₁ = x₂ := by
  simp [w950466]

private lemma w851695 {x y₁ y₂ : K} : w619308 C x y₁ = w619308 C x y₂ ↔ y₁ = y₂ := by
  simp [w619308]

private lemma w544733 (x y : K) :
    W.toAffine.Equation (w950466 C x) (w619308 C x y) ↔ (C • W).toAffine.Equation x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rw [equation_iff', equation_iff']
  convert (mul_eq_zero_iff_left (pow_ne_zero 6 hu)) using 2
  simp only [w950466, w619308, variableChange_a₁, variableChange_a₂, variableChange_a₃,
    variableChange_a₄, variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma w835213 (x y : K) :
    W.toAffine.Nonsingular (w950466 C x) (w619308 C x y) ↔ (C • W).toAffine.Nonsingular x y := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  have hY : 2 * w619308 C x y + W.a₁ * w950466 C x + W.a₃ =
      (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [w950466, w619308, variableChange_a₁, variableChange_a₃, Units.val_inv_eq_inv_val]
    field_simp
    ring
  have hX : W.a₁ * w619308 C x y - (3 * w950466 C x ^ 2 + 2 * W.a₂ * w950466 C x + W.a₄) =
      (C.u : K) ^ 4 * ((C • W).toAffine.a₁ * y -
        (3 * x ^ 2 + 2 * (C • W).toAffine.a₂ * x + (C • W).toAffine.a₄)) -
        C.s * (C.u : K) ^ 3 * (2 * y + (C • W).toAffine.a₁ * x + (C • W).toAffine.a₃) := by
    simp only [w950466, w619308, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  rw [nonsingular_iff', nonsingular_iff', w544733, hX, hY]
  refine and_congr_right' ?_
  simp only [ne_eq, ← not_and_or, not_iff_not]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hB := (mul_eq_zero.1 h₂).resolve_left (pow_ne_zero 3 hu)
    rw [hB, mul_zero, sub_zero] at h₁
    exact ⟨(mul_eq_zero.1 h₁).resolve_left (pow_ne_zero 4 hu), hB⟩
  · rintro ⟨h₁, h₂⟩
    simp [h₁, h₂]

private lemma w389390 (x y : K) :
    W.toAffine.negY (w950466 C x) (w619308 C x y) = w619308 C x ((C • W).toAffine.negY x y) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [negY, w950466, w619308, variableChange_a₁, variableChange_a₃,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma w109888 [DecidableEq K] {x₁ x₂ y₁ y₂ : K} (h₁ : (C • W).toAffine.Equation x₁ y₁)
    (h₂ : (C • W).toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂)) :
    W.toAffine.slope (w950466 C x₁) (w950466 C x₂) (w619308 C x₁ y₁) (w619308 C x₂ y₂) =
      C.u * (C • W).toAffine.slope x₁ x₂ y₁ y₂ + C.s := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (C • W).toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := hx
    obtain rfl := Y_eq_of_Y_ne h₁ h₂ rfl hy
    have hd : y₁ - (C • W).toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.2 hy
    have hD : w619308 C x₁ y₁ - w619308 C x₁ ((C • W).toAffine.negY x₁ y₁) =
        (C.u : K) ^ 3 * (y₁ - (C • W).toAffine.negY x₁ y₁) := by
      simp only [w619308]
      ring
    rw [slope_of_Y_ne rfl (by rwa [w389390, Ne, w851695]), slope_of_Y_ne rfl hy,
      w389390, hD, mul_div_assoc', div_add' _ _ _ hd,
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 3 hu) hd) hd]
    simp only [negY, w950466, w619308, variableChange_a₁, variableChange_a₂, variableChange_a₃,
      variableChange_a₄, Units.val_inv_eq_inv_val]
    field_simp
    ring
  · have hX : w950466 C x₁ ≠ w950466 C x₂ := by rwa [Ne, w527801]
    have hsub : w950466 C x₁ - w950466 C x₂ = (C.u : K) ^ 2 * (x₁ - x₂) := by
      simp only [w950466]
      ring
    have := sub_ne_zero.2 hx
    rw [slope_of_X_ne hX, slope_of_X_ne hx, hsub]
    simp only [w619308]
    field_simp
    ring

private lemma w276798 (x₁ x₂ ℓ : K) :
    W.toAffine.addX (w950466 C x₁) (w950466 C x₂) (C.u * ℓ + C.s) =
      w950466 C ((C • W).toAffine.addX x₁ x₂ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addX, w950466, variableChange_a₁, variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma w865743 (x₁ x₂ y₁ ℓ : K) :
    W.toAffine.addY (w950466 C x₁) (w950466 C x₂) (w619308 C x₁ y₁) (C.u * ℓ + C.s) =
      w619308 C ((C • W).toAffine.addX x₁ x₂ ℓ) ((C • W).toAffine.addY x₁ x₂ y₁ ℓ) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  simp only [addY, negAddY, negY, addX, w950466, w619308, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, Units.val_inv_eq_inv_val]
  field_simp
  ring

private def w535413 : (C • W).toAffine.Point → W.toAffine.Point
  | 0 => 0
  | .some x y h => .some (w950466 C x) (w619308 C x y) ((w835213 W C x y).2 h)

private def w765188 [DecidableEq K] : (C • W).toAffine.Point →+ W.toAffine.Point where
  toFun := w535413 W C
  map_zero' := rfl
  map_add' := by
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    any_goals rfl
    by_cases hxy : x₁ = x₂ ∧ y₁ = (C • W).toAffine.negY x₂ y₂
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [Point.add_of_Y_eq rfl rfl]
      exact (Point.add_of_Y_eq rfl (w389390 W C x₁ y₂).symm).symm
    · have hxy' : ¬(w950466 C x₁ = w950466 C x₂ ∧
          w619308 C x₁ y₁ = W.toAffine.negY (w950466 C x₂) (w619308 C x₂ y₂)) := by
        rintro ⟨hX, hY⟩
        rw [w527801] at hX
        subst hX
        rw [w389390, w851695] at hY
        exact hxy ⟨rfl, hY⟩
      rw [Point.add_some hxy]
      simp only [w535413]
      rw [Point.add_some hxy']
      simp only [w109888 W C h₁.1 h₂.1 hxy, w276798, w865743]

private lemma w656117 : Function.Injective (w535413 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  any_goals contradiction
  · rfl
  · simp only [w535413, Point.some.injEq, w527801] at h
    obtain ⟨rfl, h⟩ := h
    rw [w851695] at h
    subst h
    rfl

private lemma w668850 : Function.Surjective (w535413 W C) := by
  have hu : (C.u : K) ≠ 0 := C.u.ne_zero
  rintro (_ | ⟨x, y, h⟩)
  · exact ⟨0, rfl⟩
  set x' := (x - C.r) / (C.u : K) ^ 2
  set y' := (y - C.s * (x - C.r) - C.t) / (C.u : K) ^ 3
  have hX : w950466 C x' = x := by
    simp only [w950466, x']
    field_simp
    ring
  have hY : w619308 C x' y' = y := by
    simp only [w619308, x', y']
    field_simp
    ring
  refine ⟨.some x' y' ((w835213 W C x' y').1 (by rwa [hX, hY])), ?_⟩
  simp only [w535413, Point.some.injEq]
  exact ⟨hX, hY⟩

theorem w273512 : w954536 := by
  intro K _ W C
  classical
  refine ⟨AddEquiv.ofBijective (w765188 W C) ⟨w656117 W C, w668850 W C⟩, ?_⟩
  rintro (_ | ⟨x, y, h⟩) hP
  · exact absurd rfl hP
  · rfl

end w387988
