module

public import P.M57101

@[expose] public section

namespace w387988

open WeierstrassCurve

section Change

variable {F : Type} [Field F] (W : WeierstrassCurve F) (C : WeierstrassCurve.VariableChange F)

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

open Classical in
private lemma w821250 [DecidableEq F] (P Q : W.toAffine.Point) :
    w058567 W C (P + Q) = w058567 W C P + w058567 W C Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · rfl
  · rfl
  · rfl
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · change w058567 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine (Affine.Point.add_of_Y_eq (congrArg (w120108 C) hxy.1) ?_).symm
    rw [w883962, hxy.2, hxy.1]
  · have hxy' : ¬(w120108 C x₁ = w120108 C x₂ ∧ w487610 C x₁ y₁ =
        (C • W).toAffine.negY (w120108 C x₂) (w487610 C x₂ y₂)) := by
      rintro ⟨hx, hy⟩
      obtain rfl := w565811 C hx
      rw [w883962] at hy
      exact hxy ⟨rfl, w960188 C hy⟩
    change w058567 W C (_ + _) = Affine.Point.some _ _ _ + Affine.Point.some _ _ _
    rw [Affine.Point.add_some hxy, Affine.Point.add_some hxy']
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq, w484042 W C h₁.1 h₂.1 hxy, w613978,
      w907998]
    exact ⟨rfl, rfl⟩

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
  change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  exact ⟨hX, hY⟩


variable {W C}

private def w535413 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point → E.toAffine.Point
  | .zero => .zero
  | .some x y hn => .some (w120108 C x) (w487610 C x y)
      (h ▸ (w284383 W C x y).mpr hn)

private lemma w072541 (P : W.toAffine.Point) :
    w535413 (rfl : C • W = C • W) P = w058567 W C P := by
  cases P <;> rfl

open Classical in
private lemma w489053 {E : WeierstrassCurve F} (h : C • W = E)
    (P Q : W.toAffine.Point) : w535413 h (P + Q) = w535413 h P + w535413 h Q := by
  subst h
  simp only [w072541]
  exact w821250 W C P Q

private lemma w648430 {E : WeierstrassCurve F} (h : C • W = E) :
    Function.Bijective (w535413 h) := by
  subst h
  have he : w535413 (rfl : C • W = C • W) = w058567 W C := funext w072541
  rw [he]
  exact ⟨w869126 W C, w502191 W C⟩

open Classical in
private noncomputable def w594519 {E : WeierstrassCurve F} (h : C • W = E) :
    W.toAffine.Point ≃+ E.toAffine.Point :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (w535413 h) (w489053 h)) (w648430 h)

private lemma w915457 {E : WeierstrassCurve F} (h : C • W = E) (P : W.toAffine.Point)
    (hP : P ≠ 0) : (w535413 h P).xRep 0 = w120108 C (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hn => rfl

private lemma w347979 {E : WeierstrassCurve F} (h : C • W = E) (x : F) :
    w526547 E (w120108 C x) = ((C.u⁻¹ : Fˣ) : F) ^ 6 * w526547 W x := by
  subst h
  simp only [w526547, variableChange_b₂, variableChange_b₄, variableChange_b₆, w120108]
  ring

private lemma w016145 {E : WeierstrassCurve F} (h : C • W = E) :
    E.Δ = ((C.u⁻¹ : Fˣ) : F) ^ 12 * W.Δ := by
  subst h
  exact variableChange_Δ W C

open Classical in
private lemma w622563 {E : WeierstrassCurve F} (h : C • W = E)
    (p : ℕ) (T : W.toAffine.Point) (hT : addOrderOf T = p) :
    w546650 E p (w535413 h T) = w546650 W p T := by
  have w573381 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have hk : ∀ k ∈ Finset.Ico 1 p, w526547 E ((k • w535413 h T).xRep 0) =
      ((C.u⁻¹ : Fˣ) : F) ^ 6 * w526547 W ((k • T).xRep 0) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have w713276 : k • T ≠ 0 := fun h0 ↦ by
      have := addOrderOf_le_of_nsmul_eq_zero (by omega) h0
      omega
    have hmul : k • w535413 h T = w535413 h (k • T) :=
      (map_nsmul (w594519 h) k T).symm
    rw [hmul, w915457 h _ w713276, w347979 h]
  unfold w546650
  rw [Finset.prod_congr rfl hk, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico,
    w016145 h, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have h12 : ((C.u⁻¹ : Fˣ) : F) ^ (6 * ((p - 1) * 2)) = ((C.u⁻¹ : Fˣ) : F) ^ (12 * (p - 1)) := by
    ring_nf
  rw [h12, mul_div_mul_left _ _ (pow_ne_zero _ w573381)]


private lemma w348567 {E : WeierstrassCurve F} {C' : VariableChange F}
    (h : C • W = E) (h' : C' • W = E) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hc₄ : W.c₄ ≠ 0) (w857313 : W.c₆ ≠ 0) :
    (∀ P, w535413 h' P = w535413 h P) ∨ ∀ P, w535413 h' P = -w535413 h P := by
  subst h
  have w573381 : ((C.u⁻¹ : Fˣ) : F) ≠ 0 := Units.ne_zero _
  have w033666 := congrArg WeierstrassCurve.c₄ h'
  have w727708 := congrArg WeierstrassCurve.c₆ h'
  have e1 := congrArg WeierstrassCurve.a₁ h'
  have e2 := congrArg WeierstrassCurve.a₂ h'
  have w694113 := congrArg WeierstrassCurve.a₃ h'
  rw [variableChange_c₄, variableChange_c₄] at w033666
  rw [variableChange_c₆, variableChange_c₆] at w727708
  rw [variableChange_a₁, variableChange_a₁] at e1
  rw [variableChange_a₂, variableChange_a₂] at e2
  rw [variableChange_a₃, variableChange_a₃] at w694113
  have w816711 := mul_right_cancel₀ hc₄ w033666
  have w182488 := mul_right_cancel₀ w857313 w727708
  have f2 : ((C.u⁻¹ : Fˣ) : F) ^ 4 *
      (((C'.u⁻¹ : Fˣ) : F) ^ 2 - ((C.u⁻¹ : Fˣ) : F) ^ 2) = 0 := by
    linear_combination w182488 - ((C'.u⁻¹ : Fˣ) : F) ^ 2 * w816711
  have hsq : (((C'.u⁻¹ : Fˣ) : F) - ((C.u⁻¹ : Fˣ) : F)) *
      (((C'.u⁻¹ : Fˣ) : F) + ((C.u⁻¹ : Fˣ) : F)) = 0 := by
    linear_combination (mul_eq_zero.mp f2).resolve_left (pow_ne_zero 4 w573381)
  rcases mul_eq_zero.mp hsq with hm | hp
  · left
    have w920957 : ((C'.u⁻¹ : Fˣ) : F) = ((C.u⁻¹ : Fˣ) : F) := sub_eq_zero.mp hm
    rw [w920957] at e1 e2 w694113
    have hs : C'.s = C.s := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s - C.s)) = 0 := by linear_combination e1
      simpa [w573381, h2, sub_eq_zero] using this
    rw [hs] at e2
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by linear_combination e2
      simpa [w573381, h3, sub_eq_zero] using this
    rw [hr] at w694113
    have ht : C'.t = C.t := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t - C.t)) = 0 := by linear_combination w694113
      simpa [w573381, h2, sub_eq_zero] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
      rw [Affine.Point.some.injEq]
      simp only [w120108, w487610]
      rw [w920957, hs, hr, ht]
      exact ⟨rfl, rfl⟩
  · right
    have w865778 : ((C'.u⁻¹ : Fˣ) : F) = -((C.u⁻¹ : Fˣ) : F) := eq_neg_of_add_eq_zero_left hp
    rw [w865778] at e1 e2 w694113
    have hs : C'.s + C.s + W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) * (2 * (C'.s + C.s + W.a₁)) = 0 := by linear_combination -e1
      simpa [w573381, h2] using this
    have hr : C'.r = C.r := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 2 * (3 * (C'.r - C.r)) = 0 := by
        linear_combination e2 + ((C.u⁻¹ : Fˣ) : F) ^ 2 * (C'.s - C.s) * hs
      simpa [w573381, h3, sub_eq_zero] using this
    rw [hr] at w694113
    have ht : C'.t + C.t + W.a₃ + C.r * W.a₁ = 0 := by
      have : ((C.u⁻¹ : Fˣ) : F) ^ 3 * (2 * (C'.t + C.t + W.a₃ + C.r * W.a₁)) = 0 := by
        linear_combination -w694113
      simpa [w573381, h2] using this
    intro P
    cases P with
    | zero => rfl
    | some x y hn =>
      change Affine.Point.some _ _ _ = -Affine.Point.some _ _ _
      rw [Affine.Point.neg_some, Affine.Point.some.injEq, w883962]
      simp only [w120108, w487610, Affine.negY]
      rw [w865778, hr]
      constructor
      · ring
      · linear_combination ((C.u⁻¹ : Fˣ) : F) ^ 3 * (x - C.r) * hs +
          ((C.u⁻¹ : Fˣ) : F) ^ 3 * ht

end Change

private lemma w465187 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (w937355 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp only [w937355, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  field_simp
  ring

private lemma w275453 {K : Type} [Field K] (j : K) (h : j - 1728 ≠ 0) :
    (w937355 j).c₄ = j / (j - 1728) := by
  simp only [w937355, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

section Galois

variable {F : Type} [Field F]

private lemma w966438 (V : WeierstrassCurve F) :
    V.baseChange (AlgebraicClosure F) = V.map (algebraMap F (AlgebraicClosure F)) := rfl

private lemma w201454 {W N : WeierstrassCurve F} {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    C.map ((σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) :
      AlgebraicClosure F →+* AlgebraicClosure F) • W.baseChange (AlgebraicClosure F) =
        N.baseChange (AlgebraicClosure F) := by
  rw [← map_baseChange W (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F), map_variableChange,
    h, map_baseChange]

private lemma w383860 {W N : WeierstrassCurve F}
    {C : VariableChange (AlgebraicClosure F)}
    (h : C • W.baseChange (AlgebraicClosure F) = N.baseChange (AlgebraicClosure F))
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : w316265 W) :
    w465311 N σ (w535413 h P) = w535413 (w201454 h σ) (w465311 W σ P) := by
  cases P with
  | zero => rfl
  | some x y hn =>
    change Affine.Point.some _ _ _ = Affine.Point.some _ _ _
    rw [Affine.Point.some.injEq]
    simp [w120108, w487610, VariableChange.map]

end Galois

theorem w220997 : w077175 := by
  classical
  intro F _ _ W hΔ hj0 hj1
  have hd : w420111 W - 1728 ≠ 0 := sub_ne_zero.mpr hj1
  have w262005 : (w937355 (w420111 W)).Δ ≠ 0 := by
    rw [w465187 _ hd]
    exact div_ne_zero (pow_ne_zero 2 hj0) (pow_ne_zero 3 hd)
  have w347197 : w420111 (w937355 (w420111 W)) = w420111 W := by
    change (w937355 (w420111 W)).c₄ ^ 3 / (w937355 (w420111 W)).Δ = w420111 W
    rw [w275453 _ hd, w465187 _ hd]
    field_simp
  refine ⟨w262005, w347197, ?_⟩
  have : CharZero (AlgebraicClosure F) :=
    charZero_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective
  have w148024 : W.c₄ ≠ 0 := fun h ↦ hj0 (by simp [w420111, h])
  have w833170 : W.c₆ ≠ 0 := fun h ↦ hj1 (by
    have hr := W.c_relation
    rw [h] at hr
    unfold w420111
    field_simp
    linear_combination -hr)
  have : (W.baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [w966438, map_Δ]; exact ((map_ne_zero _).mpr hΔ).isUnit⟩
  have : ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)).IsElliptic :=
    ⟨by rw [w966438, map_Δ]; exact ((map_ne_zero _).mpr w262005).isUnit⟩
  have w706711 : (W.baseChange (AlgebraicClosure F)).j =
      ((w937355 (w420111 W)).baseChange (AlgebraicClosure F)).j := by
    have key : ∀ V : WeierstrassCurve F, ∀ _ : (V.baseChange (AlgebraicClosure F)).IsElliptic,
        (V.baseChange (AlgebraicClosure F)).j = algebraMap F (AlgebraicClosure F) (w420111 V) := by
      intro V _
      simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      rw [w966438, map_Δ, map_c₄, w420111, div_eq_inv_mul, map_mul, map_inv₀, map_pow]
    rw [key W inferInstance, key _ inferInstance, w347197]
  obtain ⟨C, hC⟩ := exists_variableChange_of_j_eq _ _ w706711
  have w109614 : (W.baseChange (AlgebraicClosure F)).c₄ ≠ 0 := by
    rw [w966438, map_c₄]; exact (map_ne_zero _).mpr w148024
  have w634071 : (W.baseChange (AlgebraicClosure F)).c₆ ≠ 0 := by
    rw [w966438, map_c₆]; exact (map_ne_zero _).mpr w833170
  refine ⟨w594519 hC, fun σ ↦ ?_, fun p T hT ↦ (w622563 hC p T hT).symm⟩
  rcases w348567 hC (w201454 hC σ) two_ne_zero three_ne_zero w109614 w634071
    with hs | hs
  · refine ⟨1, Or.inl rfl, fun P ↦ ?_⟩
    rw [one_smul]
    change w535413 hC (w465311 W σ P) = w465311 _ σ (w535413 hC P)
    rw [w383860 hC σ, hs]
  · refine ⟨-1, Or.inr rfl, fun P ↦ ?_⟩
    rw [neg_one_zsmul]
    change w535413 hC (w465311 W σ P) = -w465311 _ σ (w535413 hC P)
    rw [w383860 hC σ, hs, neg_neg]

end w387988
