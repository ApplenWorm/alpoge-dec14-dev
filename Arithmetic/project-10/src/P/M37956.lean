module
public import P.M20256

public section

namespace w387988

open PowerSeries WeierstrassCurve

section Affine

variable {F : Type*} [Field F] [DecidableEq F] {W : WeierstrassCurve.Affine F}

omit [DecidableEq F] in
private lemma w352055 {x y x' y' : F} {h : W.Nonsingular x y}
    {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    (Affine.Point.some x y h : W.Point) = .some x' y' h' := by
  subst hx hy
  rfl

private lemma w531741 {x₁ x₂ x₃ y₁ y₂ y₃ L ν : F}
    (h₁ : W.Nonsingular x₁ y₁) (h₂ : W.Nonsingular x₂ y₂) (h₃ : W.Nonsingular x₃ y₃)
    (hy₁ : y₁ = L * x₁ + ν) (hy₂ : y₂ = L * x₂ + ν) (w731926 : y₃ = L * x₃ + ν)
    (e₂ : x₁ + x₂ + x₃ = L ^ 2 + W.a₁ * L - W.a₂)
    (e₁ : x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = -2 * L * ν - W.a₃ * L - W.a₁ * ν + W.a₄) :
    Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ + .some x₃ y₃ h₃ = 0 := by
  suffices key : Affine.Point.some x₁ y₁ h₁ + .some x₂ y₂ h₂ = -.some x₃ y₃ h₃ by
    rw [key, neg_add_cancel]
  by_cases hx : x₁ = x₂
  · subst hx
    have hy : y₁ = y₂ := by rw [hy₁, hy₂]
    subst hy
    have hd : W.a₁ * y₁ - (3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄) +
        L * (2 * y₁ + W.a₁ * x₁ + W.a₃) = 0 := by
      rw [hy₁]
      linear_combination e₁ - 2 * x₁ * e₂
    by_cases hY : y₁ = W.negY x₁ y₁
    · exfalso
      have hW : 2 * y₁ + W.a₁ * x₁ + W.a₃ = 0 := by
        simp only [Affine.negY] at hY
        linear_combination hY
      rcases ((Affine.nonsingular_iff' _ _).mp h₁).2 with h | h
      · exact h (by linear_combination hd - L * hW)
      · exact h hW
    · have w784412 : W.slope x₁ x₁ y₁ y₁ = L := by
        rw [Affine.slope_of_Y_ne rfl hY, div_eq_iff (sub_ne_zero.mpr hY)]
        simp only [Affine.negY]
        linear_combination -hd
      rw [Affine.Point.add_of_Y_ne' hY]
      congr 1
      apply w352055
      · simp only [Affine.addX, w784412]
        linear_combination -e₂
      · simp only [Affine.negAddY, Affine.addX, w784412]
        linear_combination hy₁ - w731926 - L * e₂
  · have w784412 : W.slope x₁ x₂ y₁ y₂ = L := by
      rw [Affine.slope_of_X_ne hx, div_eq_iff (sub_ne_zero.mpr hx)]
      linear_combination hy₁ - hy₂
    rw [Affine.Point.add_of_X_ne' hx]
    congr 1
    apply w352055
    · simp only [Affine.addX, w784412]
      linear_combination -e₂
    · simp only [Affine.negAddY, Affine.addX, w784412]
      linear_combination hy₁ - w731926 - L * e₂

private def v367619 (W : WeierstrassCurve.Affine F) (l n T : F) (P : W.Point) : Prop :=
  (T = 0 ∧ P = 0) ∨ ∃ x y h, P = .some x y h ∧ x * (l * T + n) = T ∧ y * (l * T + n) = -1

private lemma w573254 {l T₁ T₂ T₃ : F} {P₁ P₂ P₃ : W.Point}
    (hc : 1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3 ≠ 0) (hT₁ : T₁ = 0)
    (V₁ : W.a₁ * l + W.a₃ * l ^ 2 =
      -(1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ + T₂ + T₃))
    (V₂ : -l = (1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ * T₂ + T₁ * T₃ + T₂ * T₃))
    (r₁ : v367619 W l 0 T₁ P₁) (r₂ : v367619 W l 0 T₂ P₂) (r₃ : v367619 W l 0 T₃ P₃) :
    P₁ + P₂ + P₃ = 0 := by
  subst hT₁
  set c := 1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3
  obtain ⟨-, rfl⟩ | ⟨x, y, h, -, -, hy⟩ := r₁
  swap
  · simp at hy
  rw [zero_add]
  obtain ⟨hT₂, rfl⟩ | ⟨x₂, y₂, h₂, rfl, hx₂, hy₂⟩ := r₂
  · subst hT₂
    have hl : l = 0 := by linear_combination -V₂
    have hT₃ : T₃ = 0 := by
      have : c * T₃ = 0 := by linear_combination V₁ - (W.a₁ + W.a₃ * l) * hl
      exact (mul_eq_zero.mp this).resolve_left hc
    obtain ⟨-, rfl⟩ | ⟨x, y, h, -, -, hy⟩ := r₃
    · rw [zero_add]
    · simp [hT₃] at hy
  obtain ⟨hT₃, rfl⟩ | ⟨x₃, y₃, h₃, rfl, hx₃, w731926⟩ := r₃
  · subst hT₃
    have hl : l = 0 := by linear_combination -V₂
    simp [hl] at hy₂
  have w739659 : l * T₂ ≠ 0 := fun h => by simp [h] at hy₂
  have w303186 : l * T₃ ≠ 0 := fun h => by simp [h] at w731926
  have hl : l ≠ 0 := left_ne_zero_of_mul w739659
  have w125447 : x₂ * l = 1 := by
    have : (x₂ * l - 1) * T₂ = 0 := by linear_combination hx₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (right_ne_zero_of_mul w739659))
  have w358091 : x₃ * l = 1 := by
    have : (x₃ * l - 1) * T₃ = 0 := by linear_combination hx₃
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (right_ne_zero_of_mul w303186))
  have hx : x₂ = x₃ := mul_right_cancel₀ hl (w125447.trans w358091.symm)
  have hsum : (y₂ + y₃ + W.a₁ * x₃ + W.a₃) * ((l * T₂) * (l * T₃) * c) = 0 := by
    linear_combination (l * T₃ * c) * hy₂ + (l * T₂ * c) * w731926 + (W.a₁ * l * T₂ * c) * hx₃ -
      l * V₁ - (W.a₁ + W.a₃ * l) * l * V₂
  have hy : y₂ = W.negY x₃ y₃ := by
    have h0 := (mul_eq_zero.mp hsum).resolve_right (mul_ne_zero (mul_ne_zero w739659 w303186) hc)
    simp only [Affine.negY]
    linear_combination h0
  exact Affine.Point.add_of_Y_eq hx hy

private lemma w892168 {l n T₁ T₂ T₃ : F} {P₁ P₂ P₃ : W.Point}
    (hc : 1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3 ≠ 0)
    (V₁ : W.a₁ * l + W.a₂ * n + W.a₃ * l ^ 2 + 2 * W.a₄ * l * n + 3 * W.a₆ * l ^ 2 * n =
      -(1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ + T₂ + T₃))
    (V₂ : W.a₁ * n + 2 * W.a₃ * l * n + W.a₄ * n ^ 2 + 3 * W.a₆ * l * n ^ 2 - l =
      (1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ * T₂ + T₁ * T₃ + T₂ * T₃))
    (V₃ : W.a₃ * n ^ 2 + W.a₆ * n ^ 3 - n =
      -(1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ * T₂ * T₃))
    (z₁ : T₁ = 0 → n = 0) (z₂ : T₂ = 0 → n = 0) (z₃ : T₃ = 0 → n = 0)
    (r₁ : v367619 W l n T₁ P₁) (r₂ : v367619 W l n T₂ P₂) (r₃ : v367619 W l n T₃ P₃) :
    P₁ + P₂ + P₃ = 0 := by
  by_cases hn : n = 0
  · subst hn
    have h3 : T₁ * T₂ * T₃ = 0 := by
      have : (1 + W.a₂ * l + W.a₄ * l ^ 2 + W.a₆ * l ^ 3) * (T₁ * T₂ * T₃) = 0 := by
        linear_combination V₃
      exact (mul_eq_zero.mp this).resolve_left hc
    rcases mul_eq_zero.mp h3 with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · exact w573254 hc h1 (by linear_combination V₁) (by linear_combination V₂)
          r₁ r₂ r₃
      · rw [add_comm P₁ P₂]
        exact w573254 hc h2 (by linear_combination V₁)
          (by linear_combination V₂) r₂ r₁ r₃
    · rw [add_comm, ← add_assoc]
      exact w573254 hc h3 (by linear_combination V₁) (by linear_combination V₂)
        r₃ r₁ r₂
  obtain ⟨x₁, y₁, h₁, rfl, hx₁, hy₁⟩ := r₁.resolve_left fun h => hn (z₁ h.1)
  obtain ⟨x₂, y₂, h₂, rfl, hx₂, hy₂⟩ := r₂.resolve_left fun h => hn (z₂ h.1)
  obtain ⟨x₃, y₃, h₃, rfl, hx₃, w731926⟩ := r₃.resolve_left fun h => hn (z₃ h.1)
  have hw₁ : l * T₁ + n ≠ 0 := fun h => by simp [h] at hy₁
  have hw₂ : l * T₂ + n ≠ 0 := fun h => by simp [h] at hy₂
  have hw₃ : l * T₃ + n ≠ 0 := fun h => by simp [h] at w731926
  have line : ∀ {x y T : F}, x * (l * T + n) = T → y * (l * T + n) = -1 →
      y = l / n * x + -1 / n := by
    intro x y T hx hy
    have : y * n = l * x - 1 := by linear_combination (1 - l * x) * hy + l * y * hx
    field_simp
    linear_combination this
  have S₂ : n ^ 2 * (T₁ * (l * T₂ + n) * (l * T₃ + n) + (l * T₁ + n) * T₂ * (l * T₃ + n) +
      (l * T₁ + n) * (l * T₂ + n) * T₃) =
      (l ^ 2 + W.a₁ * l * n - W.a₂ * n ^ 2) * ((l * T₁ + n) * (l * T₂ + n) * (l * T₃ + n)) := by
    apply mul_left_cancel₀ hc
    linear_combination
      (n ^ 4 - (l ^ 2 + W.a₁ * l * n - W.a₂ * n ^ 2) * l * n ^ 2) * V₁ -
      (2 * l * n ^ 3 - (l ^ 2 + W.a₁ * l * n - W.a₂ * n ^ 2) * l ^ 2 * n) * V₂ +
      (3 * l ^ 2 * n ^ 2 - (l ^ 2 + W.a₁ * l * n - W.a₂ * n ^ 2) * l ^ 3) * V₃
  have S₁ : n ^ 2 * (T₁ * T₂ * (l * T₃ + n) + T₁ * (l * T₂ + n) * T₃ +
      (l * T₁ + n) * T₂ * T₃) = (2 * l - W.a₃ * l * n + W.a₁ * n + W.a₄ * n ^ 2) *
      ((l * T₁ + n) * (l * T₂ + n) * (l * T₃ + n)) := by
    apply mul_left_cancel₀ hc
    linear_combination
      (-(2 * l - W.a₃ * l * n + W.a₁ * n + W.a₄ * n ^ 2) * l * n ^ 2) * V₁ -
      (n ^ 3 - (2 * l - W.a₃ * l * n + W.a₁ * n + W.a₄ * n ^ 2) * l ^ 2 * n) * V₂ +
      (3 * l * n ^ 2 - (2 * l - W.a₃ * l * n + W.a₁ * n + W.a₄ * n ^ 2) * l ^ 3) * V₃
  have w811790 := line hx₁ hy₁
  have w916864 := line hx₂ hy₂
  have w616213 := line hx₃ w731926
  have hL : l / n * n = l := div_mul_cancel₀ l hn
  have hν : -1 / n * n = -1 := div_mul_cancel₀ (-1) hn
  set L := l / n
  set ν := -1 / n
  set W₁ := l * T₁ + n
  set W₂ := l * T₂ + n
  set W₃ := l * T₃ + n
  have hD : n ^ 2 * (W₁ * W₂ * W₃) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hn) (mul_ne_zero (mul_ne_zero hw₁ hw₂) hw₃)
  refine w531741 h₁ h₂ h₃ w811790 w916864 w616213 ?_ ?_
  · have key : (x₁ + x₂ + x₃ - (L ^ 2 + W.a₁ * L - W.a₂)) * (n ^ 2 * (W₁ * W₂ * W₃)) = 0 := by
      linear_combination n ^ 2 * W₂ * W₃ * hx₁ + n ^ 2 * W₁ * W₃ * hx₂ + n ^ 2 * W₁ * W₂ * hx₃ -
        (L * n + l) * (W₁ * W₂ * W₃) * hL - W.a₁ * n * (W₁ * W₂ * W₃) * hL + S₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hD)
  · have key : (x₁ * x₂ + x₁ * x₃ + x₂ * x₃ - (-2 * L * ν - W.a₃ * L - W.a₁ * ν + W.a₄)) *
        (n ^ 2 * (W₁ * W₂ * W₃)) = 0 := by
      linear_combination n ^ 2 * W₃ * x₂ * W₂ * hx₁ + n ^ 2 * W₂ * x₃ * W₃ * hx₁ +
        n ^ 2 * W₃ * T₁ * hx₂ + n ^ 2 * W₁ * x₃ * W₃ * hx₂ + n ^ 2 * W₂ * T₁ * hx₃ +
        n ^ 2 * W₁ * T₂ * hx₃ + (2 * ν * n + W.a₃ * n) * (W₁ * W₂ * W₃) * hL +
        (2 * l + W.a₁ * n) * (W₁ * W₂ * W₃) * hν + S₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hD)

end Affine

private lemma w771976 {k : Type} [Field k] {W : WeierstrassCurve k}
    {P : k⟦X⟧ × k⟦X⟧} (hP : w455211 W P) (ht : P.1 = 0) : P.2 = 0 := by
  obtain ⟨-, hw, h⟩ := hP
  rw [ht] at h
  have h' : P.2 * (1 - C W.a₃ * P.2 - C W.a₆ * P.2 ^ 2) = 0 := by linear_combination h
  refine (mul_eq_zero.mp h').resolve_right fun h0 => ?_
  have := congrArg constantCoeff h0
  simp [hw] at this

open scoped Classical in
theorem w801223 : w715200 := by
  intro k K _ _ _ W ι hι P Q S P' Q' S' hP hQ hS hcol hP' hQ' hS'
  obtain ⟨l, n, hl, hLP, w862032, w147088, V₁, V₂, V₃⟩ := hcol
  have hC : ∀ a : k, ι (C a) = algebraMap k K a := fun a => ι.commutes a
  have hc0 : (1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 : k⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [hl] at this
  have hc := (map_ne_zero_iff ι hι).mpr hc0
  simp only [map_add, map_mul, map_pow, map_one, hC] at hc
  have w423832 := congrArg ι V₁
  have w335267 := congrArg ι V₂
  have w444079 := congrArg ι V₃
  simp only [map_add, map_mul, map_neg, map_sub, map_pow, map_ofNat, map_one, hC] at w423832 w335267 w444079
  have rep : ∀ {R : k⟦X⟧ × k⟦X⟧} {R' : (W.baseChange K).toAffine.Point}, R.2 = l * R.1 + n →
      v760179 W ι R R' → v367619 (W.baseChange K).toAffine (ι l) (ι n) (ι R.1) R' := by
    intro R R' hL hR
    have hLK : ι R.2 = ι l * ι R.1 + ι n := by rw [hL, map_add, map_mul]
    rcases hR with ⟨h0, rfl⟩ | ⟨x, y, h, rfl, hx, hy⟩
    · exact Or.inl ⟨by rw [h0, map_zero], rfl⟩
    · exact Or.inr ⟨x, y, h, rfl, by rwa [← hLK], by rwa [← hLK]⟩
  have zero : ∀ {R : k⟦X⟧ × k⟦X⟧}, w455211 W R → R.2 = l * R.1 + n →
      ι R.1 = 0 → ι n = 0 := by
    intro R hR hL h0
    have h1 : R.1 = 0 := hι (by rw [h0, map_zero])
    have h2 := w771976 hR h1
    rw [h1, h2, mul_zero, zero_add] at hL
    rw [← hL, map_zero]
  exact w892168 (W := (W.baseChange K).toAffine) hc w423832 w335267 w444079
    (zero hP hLP) (zero hQ w862032) (zero hS w147088) (rep hLP hP') (rep w862032 hQ') (rep w147088 hS')

end w387988
