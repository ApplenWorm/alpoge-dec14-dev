module

public import P.M77467

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

private def w120108 (x : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x - C.r)

private def w487610 (x y : F) : F :=
  ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y - C.s * (x - C.r) - C.t)

private lemma w299839 (x y : F) :
    (C • W).toAffine.polynomial.evalEval (w120108 C x) (w487610 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * W.toAffine.polynomial.evalEval x y := by
  rw [Affine.evalEval_polynomial, Affine.evalEval_polynomial]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, w120108, w487610]
  ring

private lemma w212311 (x y : F) :
    (C • W).toAffine.polynomialX.evalEval (w120108 C x) (w487610 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 4 * (W.toAffine.polynomialX.evalEval x y +
        C.s * W.toAffine.polynomialY.evalEval x y) := by
  rw [Affine.evalEval_polynomialX, Affine.evalEval_polynomialX, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₄,
    w120108, w487610]
  ring

private lemma w260877 (x y : F) :
    (C • W).toAffine.polynomialY.evalEval (w120108 C x) (w487610 C x y) =
      ((C.u⁻¹ : Fˣ) : F) ^ 3 * W.toAffine.polynomialY.evalEval x y := by
  rw [Affine.evalEval_polynomialY, Affine.evalEval_polynomialY]
  simp only [variableChange_a₁, variableChange_a₃, w120108, w487610]
  ring

private lemma w566520 (x y : F) :
    (C • W).toAffine.Equation (w120108 C x) (w487610 C x y) ↔
      W.toAffine.Equation x y := by
  rw [Affine.Equation, Affine.Equation, w299839, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (Units.ne_zero _))]

private lemma w284383 (x y : F) :
    (C • W).toAffine.Nonsingular (w120108 C x) (w487610 C x y) ↔
      W.toAffine.Nonsingular x y := by
  have w573381 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [Affine.Nonsingular, Affine.Nonsingular, w566520,
    w212311, w260877]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra! hc
    rcases h with h | h <;> apply h <;> simp [hc.1, hc.2]
  · by_cases hY : W.toAffine.polynomialY.evalEval x y = 0
    · left
      rw [hY, mul_zero, add_zero]
      exact mul_ne_zero (pow_ne_zero _ w573381) (h.resolve_right (not_not.mpr hY))
    · exact Or.inr (mul_ne_zero (pow_ne_zero _ w573381) hY)

private lemma w565811 {x₁ x₂ : F}
    (h : w120108 C x₁ = w120108 C x₂) : x₁ = x₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 2 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma w960188 {x y₁ y₂ : F}
    (h : w487610 C x y₁ = w487610 C x y₂) : y₁ = y₂ := by
  have := mul_left_cancel₀ (pow_ne_zero 3 (Units.ne_zero C.u⁻¹)) h
  linear_combination this

private lemma w883962 (x y : F) :
    (C • W).toAffine.negY (w120108 C x) (w487610 C x y) =
      w487610 C x (W.toAffine.negY x y) := by
  simp only [Affine.negY, variableChange_a₁, variableChange_a₃, w120108, w487610]
  ring

private lemma w484042 [DecidableEq F] {x₁ x₂ y₁ y₂ : F}
    (h₁ : W.toAffine.Equation x₁ y₁) (h₂ : W.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂)) :
    (C • W).toAffine.slope (w120108 C x₁) (w120108 C x₂)
        (w487610 C x₁ y₁) (w487610 C x₂ y₂) =
      ((C.u⁻¹ : Fˣ) : F) * (W.toAffine.slope x₁ x₂ y₁ y₂ - C.s) := by
  have w573381 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ W.toAffine.negY x₂ y₂ := fun hy ↦ hxy ⟨hx, hy⟩
    obtain rfl := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
    subst hx
    have hy' : w487610 C x₁ y₁ ≠
        (C • W).toAffine.negY (w120108 C x₁) (w487610 C x₁ y₁) := by
      rw [w883962]
      exact fun h ↦ hy (w960188 C h)
    have hd : y₁ - W.toAffine.negY x₁ y₁ ≠ 0 := sub_ne_zero.mpr hy
    rw [Affine.slope_of_Y_ne rfl hy', Affine.slope_of_Y_ne rfl hy, w883962]
    have hden : w487610 C x₁ y₁ - w487610 C x₁ (W.toAffine.negY x₁ y₁) =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - W.toAffine.negY x₁ y₁) := by
      simp only [w487610]
      ring
    have hnum : 3 * w120108 C x₁ ^ 2 + 2 * (C • W).toAffine.a₂ * w120108 C x₁ +
        (C • W).toAffine.a₄ - (C • W).toAffine.a₁ * w487610 C x₁ y₁ =
        ((C.u⁻¹ : Fˣ) : F) ^ 4 * (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁ -
          C.s * (y₁ - W.toAffine.negY x₁ y₁)) := by
      simp only [Affine.negY, variableChange_a₁, variableChange_a₂, variableChange_a₄,
        w120108, w487610]
      ring
    rw [hden, hnum]
    field_simp
  · have hx' : w120108 C x₁ ≠ w120108 C x₂ :=
      fun h ↦ hx (w565811 C h)
    have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    rw [Affine.slope_of_X_ne hx', Affine.slope_of_X_ne hx]
    have hden : w120108 C x₁ - w120108 C x₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 2 * (x₁ - x₂) := by
      simp only [w120108]
      ring
    have hnum : w487610 C x₁ y₁ - w487610 C x₂ y₂ =
        ((C.u⁻¹ : Fˣ) : F) ^ 3 * (y₁ - y₂ - C.s * (x₁ - x₂)) := by
      simp only [w487610]
      ring
    rw [hden, hnum]
    field_simp

private lemma w613978 (x₁ x₂ ℓ : F) :
    (C • W).toAffine.addX (w120108 C x₁) (w120108 C x₂)
        (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      w120108 C (W.toAffine.addX x₁ x₂ ℓ) := by
  simp only [Affine.addX, variableChange_a₁, variableChange_a₂, w120108]
  ring

private lemma w907998 (x₁ x₂ y₁ ℓ : F) :
    (C • W).toAffine.addY (w120108 C x₁) (w120108 C x₂)
        (w487610 C x₁ y₁) (((C.u⁻¹ : Fˣ) : F) * (ℓ - C.s)) =
      w487610 C (W.toAffine.addX x₁ x₂ ℓ) (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, w120108, w487610]
  ring

private def w058567 : W.toAffine.Point → (C • W).toAffine.Point
  | .zero => .zero
  | .some x y h => .some _ _ ((w284383 W C x y).mpr h)

private lemma w821250 [DecidableEq F] (P Q : W.toAffine.Point) :
    w058567 W C (P + Q) = w058567 W C P + w058567 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · show w058567 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (w120108 C) hxy.1) ?_).symm
    rw [w883962, hxy.2, hxy.1]
  · have hxy' : ¬(w120108 C x₁ = w120108 C x₂ ∧ w487610 C x₁ y₁ =
        (C • W).toAffine.negY (w120108 C x₂) (w487610 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := w565811 C hx
      rw [w883962] at hy
      exact hxy ⟨rfl, w960188 C hy⟩
    show w058567 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, w484042 W C h₁.1 h₂.1 hxy, w613978,
      w907998]
    exact ⟨rfl, rfl⟩

private def w764885 [DecidableEq F] :
    W.toAffine.Point →+ (C • W).toAffine.Point where
  toFun := w058567 W C
  map_zero' := rfl
  map_add' := w821250 W C

private lemma w869126 :
    Function.Injective (w058567 W C) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · exact absurd h.symm (Affine.Point.some_ne_zero _)
  · exact absurd h (Affine.Point.some_ne_zero _)
  · have h' : Affine.Point.some _ _ _ = Affine.Point.some _ _ _ := h
    rw [Affine.Point.some.injEq] at h'
    obtain rfl := w565811 C h'.1
    obtain rfl := w960188 C h'.2
    rfl

private lemma w502191 :
    Function.Surjective (w058567 W C) := by
  rintro (_ | ⟨x', y', h'⟩)
  · exact ⟨.zero, rfl⟩
  have hvu : ((C.u⁻¹ : Fˣ) : F) * C.u = 1 := Units.inv_mul C.u
  have hX : w120108 C ((C.u : F) ^ 2 * x' + C.r) = x' := by
    simp only [w120108]
    linear_combination (((C.u⁻¹ : Fˣ) : F) * C.u + 1) * x' * hvu
  have hY : w487610 C ((C.u : F) ^ 2 * x' + C.r)
      ((C.u : F) ^ 3 * y' + (C.u : F) ^ 2 * C.s * x' + C.t) = y' := by
    simp only [w487610]
    linear_combination (((C.u⁻¹ : Fˣ) : F) ^ 2 * (C.u : F) ^ 2 +
      ((C.u⁻¹ : Fˣ) : F) * C.u + 1) * y' * hvu
  refine ⟨.some _ _ ((w284383 W C _ _).mp (by rw [hX, hY]; exact h')), ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩

theorem w130068 : w598862 := by
  intro W C
  refine ⟨AddEquiv.ofBijective (w764885 W C)
    ⟨w869126 W C, w502191 W C⟩,
    ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2, -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r),
    pow_ne_zero _ (Units.ne_zero _), fun x y h ↦ ?_⟩
  have hx : w120108 C x =
      ((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * x + -(((C.u⁻¹ : ℚˣ) : ℚ) ^ 2 * C.r) := by
    simp only [w120108]
    ring
  refine ⟨w487610 C x y, hx ▸ (w284383 W C x y).mpr h, ?_⟩
  show Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hx, rfl⟩

end w387988
