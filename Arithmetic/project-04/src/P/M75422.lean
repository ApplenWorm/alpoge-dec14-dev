module
public import P.M50496

@[expose] public section

namespace w387988.w875162.w947916

open scoped Classical

namespace w194878

theorem w141707 {F : Type} [Field F] {W : WeierstrassCurve F} {P Q : W.toAffine.Point}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (h2 : Q + Q = 0) (hx : P.xRep 0 = Q.xRep 0) : P = Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x₁ y₁ h₁ =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x₂ y₂ h₂ =>
      have hx' : x₁ = x₂ := by simpa [WeierstrassCurve.Affine.Point.xRep] using hx
      subst hx'
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with rfl | rfl
      · rfl
      · exact (WeierstrassCurve.Affine.Point.neg_some h₂).symm.trans
          (neg_eq_of_add_eq_zero_left h2)

theorem w249361 (Λ : PeriodPair) :
    w266749 (w923474 (Λ.g₂ / 108) (Λ.g₃ / 216)) Λ := by
  constructor <;>
    simp only [w923474, WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] <;> ring

theorem w936971 {Λ : PeriodPair} {z : ℂ} (α β : ℚ) (hz : z = α * Λ.ω₁ + β * Λ.ω₂)
    (h : ¬ (α.den = 1 ∧ β.den = 1)) : z ∉ Λ.lattice := by
  rw [hz, PeriodPair.mul_ω₁_add_mul_ω₂_mem_lattice]
  exact h

theorem w039006 (Λ : PeriodPair) {z : ℂ} (h : 2 * z ∈ Λ.lattice) :
    Λ.derivWeierstrassP z = 0 := by
  have h1 := Λ.derivWeierstrassP_sub_coe z ⟨2 * z, h⟩
  rw [show z - ((⟨2 * z, h⟩ : Λ.lattice) : ℂ) = -z by push_cast; ring,
    Λ.derivWeierstrassP_neg] at h1
  linear_combination -h1 / 2

theorem w363226 (Λ : PeriodPair) {z : ℂ} (hz : z ∉ Λ.lattice) (h : 2 * z ∈ Λ.lattice) :
    4 * Λ.weierstrassP z ^ 3 - Λ.g₂ * Λ.weierstrassP z - Λ.g₃ = 0 := by
  rw [← Λ.derivWeierstrassP_sq z hz, w039006 Λ h]
  ring

theorem w716509 (hA : w113605) (Λ : PeriodPair) {z w : ℂ} (hz : z ∉ Λ.lattice)
    (hw : w ∉ Λ.lattice) (w503105 : 2 * w ∈ Λ.lattice) (hzw : z - w ∉ Λ.lattice) :
    Λ.weierstrassP z ≠ Λ.weierstrassP w := by
  intro he
  obtain ⟨φ, -, w441061, hx⟩ := hA _ Λ (w249361 Λ)
  have hP : φ z ≠ 0 := fun h => hz ((w441061 z).1 h)
  have hQ : φ w ≠ 0 := fun h => hw ((w441061 w).1 h)
  have h2 : φ w + φ w = 0 := by
    rw [← map_add, w441061, ← two_mul]
    exact w503105
  have hxe : (φ z).xRep 0 = (φ w).xRep 0 := by rw [hx z hz, hx w hw, he]
  exact hzw ((w441061 _).1 (by rw [map_sub, w141707 hP hQ h2 hxe, sub_self]))

theorem w613792 (e₁ e₂ e₃ g₂ g₃ : ℂ) (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0)
    (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0) (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h12 : e₁ ≠ e₂)
    (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃) :
    (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      -(g₂ ^ 3 - 27 * g₃ ^ 2) / 2 := by
  have w236228 : 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h12)
    linear_combination h₁ - h₂
  have w793506 : 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h13)
    linear_combination h₁ - h₃
  have hs : e₁ + e₂ + e₃ = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.2 h23)
    linear_combination (w236228 - w793506) / 4
  have w567686 : e₃ = -e₁ - e₂ := by linear_combination hs
  have hg₃ : g₃ = 4 * e₁ ^ 3 - g₂ * e₁ := by linear_combination -h₁
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by linear_combination -w236228
  rw [hg₃, hg₂, w567686]
  ring

end w194878

open w194878 in
theorem w918630 : w194878 := by
  intro hA Λ
  have h₁ : Λ.ω₁ / 2 ∉ Λ.lattice := Λ.ω₁_div_two_notMem_lattice
  have h₂ : Λ.ω₂ / 2 ∉ Λ.lattice := Λ.ω₂_div_two_notMem_lattice
  have h₃ : (Λ.ω₁ + Λ.ω₂) / 2 ∉ Λ.lattice :=
    w936971 (1 / 2) (1 / 2) (by push_cast; ring) (by norm_num)
  have d₁ : 2 * (Λ.ω₁ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₁_mem_lattice
  have d₂ : 2 * (Λ.ω₂ / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact Λ.ω₂_mem_lattice
  have d₃ : 2 * ((Λ.ω₁ + Λ.ω₂) / 2) ∈ Λ.lattice := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact add_mem Λ.ω₁_mem_lattice Λ.ω₂_mem_lattice
  refine w613792 _ _ _ _ _ (w363226 Λ h₁ d₁) (w363226 Λ h₂ d₂)
    (w363226 Λ h₃ d₃) (w716509 hA Λ h₁ h₂ d₂ ?_)
    (w716509 hA Λ h₁ h₃ d₃ ?_) (w716509 hA Λ h₂ h₃ d₃ ?_)
  · exact w936971 (1 / 2) (-1 / 2) (by push_cast; ring) (by norm_num)
  · exact w936971 0 (-1 / 2) (by push_cast; ring) (by norm_num)
  · exact w936971 (-1 / 2) 0 (by push_cast; ring) (by norm_num)

end w387988.w875162.w947916
