module

public import P.M20256

@[expose] public section

namespace w387988.w135497

open WeierstrassCurve Polynomial

open scoped Classical

section w438001

variable {L : Type*} [Field L]

structure w202531 (E : WeierstrassCurve L) (x₀ y₀ : L) : Prop where
  eqn : y₀ ^ 2 + E.a₁ * x₀ * y₀ + E.a₃ * y₀ = x₀ ^ 3 + E.a₂ * x₀ ^ 2 + E.a₄ * x₀ + E.a₆
  dX : E.a₁ * y₀ = 3 * x₀ ^ 2 + 2 * E.a₂ * x₀ + E.a₄
  w492105 : 2 * y₀ + E.a₁ * x₀ + E.a₃ = 0

variable {E : WeierstrassCurve L} {x₀ y₀ : L}

lemma w311203 (h : w202531 E x₀ y₀) (x y : L) :
    E.toAffine.Equation x y ↔ (y - y₀) ^ 2 + E.a₁ * (x - x₀) * (y - y₀) -
      (E.a₂ + 3 * x₀) * (x - x₀) ^ 2 = (x - x₀) ^ 3 := by
  rw [Affine.equation_iff]
  constructor <;> intro hxy
  · linear_combination hxy - h.eqn - (x - x₀) * h.dX - (y - y₀) * h.w492105
  · linear_combination hxy + h.eqn + (x - x₀) * h.dX + (y - y₀) * h.w492105

lemma w519826 (h : w202531 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : ¬(x = x₀ ∧ y = y₀) := by
  rintro ⟨rfl, rfl⟩
  rcases ((Affine.nonsingular_iff' _ _).1 hn).2 with h1 | h1
  · exact h1 (by linear_combination h.dX)
  · exact h1 h.w492105

lemma w904447 (h : w202531 E x₀ y₀) {x y : L}
    (hn : E.toAffine.Nonsingular x y) : x - x₀ ≠ 0 := by
  intro hu
  have hs := (w311203 h x y).1 hn.1
  have w573381 : (y - y₀) ^ 2 = 0 := by rw [hu] at hs; linear_combination hs
  exact w519826 h hn
    ⟨sub_eq_zero.1 hu, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 w573381)⟩

def w051805 (x₀ y₀ γ x y : L) : L := (y - y₀) - γ * (x - x₀)

lemma w701606 (h : w202531 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (x y : L) : w051805 x₀ y₀ α x (E.toAffine.negY x y) = -w051805 x₀ y₀ β x y := by
  simp only [w051805, Affine.negY]
  linear_combination -h.w492105 - (x - x₀) * hsum

lemma w242361 (h : w202531 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hxy : E.toAffine.Equation x y) :
    w051805 x₀ y₀ α x y * w051805 x₀ y₀ β x y = (x - x₀) ^ 3 := by
  have hs := (w311203 h x y).1 hxy
  simp only [w051805]
  linear_combination hs - (x - x₀) * (y - y₀) * hsum + (x - x₀) ^ 2 * w728137

lemma w522319 (h : w202531 E x₀ y₀) {α β : L} (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) {x y : L} (hn : E.toAffine.Nonsingular x y) :
    w051805 x₀ y₀ α x y ≠ 0 ∧ w051805 x₀ y₀ β x y ≠ 0 := by
  have hm := w242361 h hsum w728137 hn.1
  have hu := w904447 h hn
  have h3 : (x - x₀) ^ 3 ≠ 0 := pow_ne_zero 3 hu
  rw [← hm] at h3
  exact ⟨left_ne_zero_of_mul h3, right_ne_zero_of_mul h3⟩

lemma w538791 (h : w202531 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂) :
    y₂ - y₀ = ℓ * (x₂ - x₀) + (y₁ - y₀ - ℓ * (x₁ - x₀)) ∧
    (x₁ - x₀) * (x₂ - x₀) + (x₁ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) +
        (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) =
      -(y₁ - y₀ - ℓ * (x₁ - x₀)) * (2 * ℓ + E.a₁) ∧
    (x₁ - x₀) * (x₂ - x₀) * (E.toAffine.addX x₁ x₂ ℓ - x₀) = (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 := by
  have H := Affine.addPolynomial_slope h₁ h₂ hxy
  rw [← hℓ] at H
  have H0 := congrArg (Polynomial.eval x₀) H
  have H1 := congrArg (Polynomial.eval (x₀ + 1)) H
  simp only [Affine.addPolynomial, Affine.linePolynomial, Affine.polynomial, eval_neg, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, Affine.addX] at H0 H1
  simp only [Affine.addX]
  refine ⟨?_, ?_, ?_⟩
  · by_cases hx : x₁ = x₂
    · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
      have := Affine.Y_eq_of_Y_ne h₁ h₂ hx hy
      subst hx this
      ring
    · rw [hℓ, Affine.slope_of_X_ne hx]
      have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
      field_simp
      ring
  · linear_combination H1 - H0 - h.dX - ℓ * h.w492105
  · linear_combination -H0 + h.eqn + (y₁ - y₀ - ℓ * (x₁ - x₀)) * h.w492105

lemma w536740 (h : w202531 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ γ : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hγ : γ ^ 2 + E.a₁ * γ - (E.a₂ + 3 * x₀) = 0) :
    w051805 x₀ y₀ γ x₁ y₁ * w051805 x₀ y₀ γ x₂ y₂ *
        w051805 x₀ y₀ γ (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) =
      (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 3 := by
  obtain ⟨w667311, w441559, w166399⟩ := w538791 h h₁ h₂ hxy hℓ
  simp only [w051805, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((y₁ - y₀ - γ * (x₁ - x₀)) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      γ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀))) * w667311 +
    (ℓ - γ) ^ 3 * w166399 + (ℓ - γ) ^ 2 * (y₁ - y₀ - ℓ * (x₁ - x₀)) * w441559 +
    (ℓ - γ) * (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * hγ

lemma w174608 (h : w202531 E x₀ y₀) {x₁ y₁ x₂ y₂ ℓ α : L}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂)) (hℓ : ℓ = E.toAffine.slope x₁ x₂ y₁ y₂)
    (hsum : α + α = -E.a₁) (w728137 : α * α = -(E.a₂ + 3 * x₀)) :
    (x₁ - x₀) * w051805 x₀ y₀ α x₂ y₂ *
        w051805 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (x₂ - x₀) * w051805 x₀ y₀ α x₁ y₁ *
        w051805 x₀ y₀ α (E.toAffine.addX x₁ x₂ ℓ) (E.toAffine.negAddY x₁ x₂ y₁ ℓ) +
      (E.toAffine.addX x₁ x₂ ℓ - x₀) * w051805 x₀ y₀ α x₁ y₁ * w051805 x₀ y₀ α x₂ y₂ =
    0 := by
  obtain ⟨w667311, w441559, w166399⟩ := w538791 h h₁ h₂ hxy hℓ
  simp only [w051805, Affine.negAddY, Affine.addX] at *
  linear_combination
    ((x₁ - x₀) * (ℓ * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₁) + y₁ - y₀ -
      α * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀)) +
      (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂ - x₀) * (y₁ - y₀ - α * (x₁ - x₀))) * w667311 +
    3 * (ℓ - α) ^ 2 * w166399 + 2 * (ℓ - α) * (y₁ - y₀ - ℓ * (x₁ - x₀)) * w441559 +
    (y₁ - y₀ - ℓ * (x₁ - x₀)) ^ 2 * ((2 * α - ℓ) * hsum - w728137)

end w438001

section w933226

variable {L : Type*} [Field L] {E : WeierstrassCurve L} {x₀ y₀ α β : L}

noncomputable def w615795 (x₀ y₀ α β : L) : E.toAffine.Point → L
  | .zero => 1
  | .some x y _ => w051805 x₀ y₀ α x y / w051805 x₀ y₀ β x y

noncomputable def w143567 (x₀ y₀ α : L) : E.toAffine.Point → L
  | .zero => 0
  | .some x y _ => (x - x₀) / w051805 x₀ y₀ α x y

lemma w717161 (h : w202531 E x₀ y₀) (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) : w615795 x₀ y₀ α β P ≠ 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact one_ne_zero
  · exact div_ne_zero (w522319 h hsum w728137 hn).1
      (w522319 h hsum w728137 hn).2

lemma w678943 (h : w202531 E x₀ y₀) (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    w615795 x₀ y₀ α β (P + Q) = w615795 x₀ y₀ α β P * w615795 x₀ y₀ α β Q := by
  have hα : α ^ 2 + E.a₁ * α - (E.a₂ + 3 * x₀) = 0 := by linear_combination α * hsum - w728137
  have hβ : β ^ 2 + E.a₁ * β - (E.a₂ + 3 * x₀) = 0 := by linear_combination β * hsum - w728137
  have hsum' : β + α = -E.a₁ := by linear_combination hsum
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  · obtain ⟨hα₂, w791227⟩ := w522319 h hsum w728137 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (1 : L) = _
      simp only [w615795]
      rw [w701606 h hsum, w701606 h hsum']
      field_simp
    · rw [Affine.Point.add_some hxy]
      simp only [w615795]
      obtain ⟨hα₁, hβ₁⟩ := w522319 h hsum w728137 h₁
      obtain ⟨hα₃, w002679⟩ := w522319 h hsum w728137 (Affine.nonsingular_add h₁ h₂ hxy)
      have hA := w536740 h h₁.1 h₂.1 hxy rfl hα
      have hB := w536740 h h₁.1 h₂.1 hxy rfl hβ
      simp only [Affine.addY] at hα₃ w002679 ⊢
      rw [w701606 h hsum] at hα₃ ⊢
      rw [w701606 h hsum'] at w002679 ⊢
      rw [div_mul_div_comm, div_eq_div_iff w002679 (mul_ne_zero hβ₁ w791227)]
      linear_combination hA - hB

lemma w874688 (h : w202531 E x₀ y₀) (hsum : α + α = -E.a₁)
    (w728137 : α * α = -(E.a₂ + 3 * x₀)) (P Q : E.toAffine.Point) :
    w143567 x₀ y₀ α (P + Q) = w143567 x₀ y₀ α P + w143567 x₀ y₀ α Q := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩ <;> rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · exact (zero_add _).symm
  · exact (zero_add _).symm
  · exact (add_zero _).symm
  · obtain ⟨hα₂, -⟩ := w522319 h hsum w728137 h₂
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · rw [Affine.Point.add_of_Y_eq hxy.1 hxy.2]
      obtain ⟨rfl, rfl⟩ := hxy
      show (0 : L) = _
      simp only [w143567]
      rw [w701606 h hsum, div_neg, neg_add_cancel]
    · rw [Affine.Point.add_some hxy]
      simp only [w143567]
      obtain ⟨hα₁, -⟩ := w522319 h hsum w728137 h₁
      obtain ⟨hα₃, -⟩ := w522319 h hsum w728137 (Affine.nonsingular_add h₁ h₂ hxy)
      have hS := w174608 h h₁.1 h₂.1 hxy rfl hsum w728137
      simp only [Affine.addY] at hα₃ ⊢
      rw [w701606 h hsum] at hα₃ ⊢
      rw [div_add_div _ _ hα₁ hα₂, div_eq_div_iff hα₃ (mul_ne_zero hα₁ hα₂)]
      linear_combination hS

noncomputable def w077894 (h : w202531 E x₀ y₀) (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ Additive Lˣ where
  toFun P := Additive.ofMul (Units.mk0 (w615795 x₀ y₀ α β P) (w717161 h hsum w728137 P))
  map_zero' := by
    show Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    rfl
  map_add' P Q := by
    show Additive.ofMul _ = Additive.ofMul (_ * _)
    congr 1
    ext
    exact w678943 h hsum w728137 P Q

noncomputable def w043644 (h : w202531 E x₀ y₀) (hsum : α + α = -E.a₁)
    (w728137 : α * α = -(E.a₂ + 3 * x₀)) : E.toAffine.Point →+ L where
  toFun := w143567 x₀ y₀ α
  map_zero' := rfl
  map_add' := w874688 h hsum w728137

lemma w350799 (h : w202531 E x₀ y₀) (hsum : α + β = -E.a₁)
    (w728137 : α * β = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    w615795 x₀ y₀ α β (z • P) = w615795 x₀ y₀ α β P ^ z := by
  show ((Additive.toMul (w077894 h hsum w728137 (z • P)) : Lˣ) : L) =
    ((Additive.toMul (w077894 h hsum w728137 P) : Lˣ) : L) ^ z
  rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val]

lemma w959725 (h : w202531 E x₀ y₀) (hsum : α + α = -E.a₁)
    (w728137 : α * α = -(E.a₂ + 3 * x₀)) (z : ℤ) (P : E.toAffine.Point) :
    w143567 x₀ y₀ α (z • P) = z * w143567 x₀ y₀ α P := by
  show w043644 h hsum w728137 (z • P) = z * w043644 h hsum w728137 P
  rw [map_zsmul, zsmul_eq_mul]

lemma w069800 (h : w202531 E x₀ y₀) (w713276 : α ≠ β)
    (P : E.toAffine.Point) (hP : w615795 x₀ y₀ α β P = 1) : P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [w615795] at hP
    have hβ : w051805 x₀ y₀ β x y ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hP
      exact zero_ne_one hP
    have he := (div_eq_one_iff_eq hβ).1 hP
    simp only [w051805] at he
    have hm : (β - α) * (x - x₀) = 0 := by linear_combination he
    rcases mul_eq_zero.1 hm with h1 | h1
    · exact w713276 (sub_eq_zero.1 h1).symm
    · exact w904447 h hn h1

lemma w213889 (h : w202531 E x₀ y₀) (hsum : α + α = -E.a₁)
    (w728137 : α * α = -(E.a₂ + 3 * x₀)) (P : E.toAffine.Point) (hP : w143567 x₀ y₀ α P = 0) :
    P = 0 := by
  rcases P with _ | ⟨x, y, hn⟩
  · rfl
  · exfalso
    simp only [w143567] at hP
    rcases div_eq_zero_iff.1 hP with h1 | h1
    · exact w904447 h hn h1
    · exact (w522319 h hsum w728137 hn).1 h1

lemma w082851 (P : E.toAffine.Point) :
    w615795 x₀ y₀ β α P = (w615795 x₀ y₀ α β P)⁻¹ := by
  rcases P with _ | ⟨x, y, hn⟩
  · exact inv_one.symm
  · exact (inv_div _ _).symm

end w933226

end w387988.w135497
