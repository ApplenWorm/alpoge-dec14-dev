module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem w040585 {e : ℕ} {a : ℤ_[p]}
    (h : (p : ℤ_[p]) ^ (e + 1) ∣ (p : ℤ_[p]) ^ e * a) : (p : ℤ_[p]) ∣ a := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rwa [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ hp)] at h

private theorem w708210 {e : ℕ} {a : ℤ_[p]} (h : (p : ℤ_[p]) ∣ a) :
    (p : ℤ_[p]) ^ (e + 1) ∣ (p : ℤ_[p]) ^ e * a := by
  rw [pow_succ]
  exact mul_dvd_mul_left _ h

private theorem w083252 (hq : w552312) {W : WeierstrassCurve ℤ_[p]}
    {k : ℕ} (hW : w213565 W (2 * k + 1)) (hb : (p : ℤ_[p]) ^ (2 * k + 5) ∣ W.b₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w213565 W' (2 * k + 2) := by
  obtain ⟨⟨h₁, h₂, ⟨α, hα⟩, h₄, ⟨γ, hγ⟩⟩, h₂'⟩ := hW
  rw [pow_one] at h₁
  rw [show (2 * k + 1 + 4) / 2 = k + 2 by omega] at hα
  rw [show (2 * k + 1 + 5) / 2 = k + 3 by omega] at h₄
  have hb' : W.b₆ = (p : ℤ_[p]) ^ (2 * k + 4) * (α ^ 2 - 4 * 1 * -γ) := by
    rw [b₆, hα, hγ]
    ring
  rw [hb'] at hb
  obtain ⟨x, hx₁, hx₂⟩ :=
    hq p 1 α (-γ) PadicInt.prime_p.not_dvd_one (w040585 hb)
  refine ⟨_, ⟨0, 0, (p : ℤ_[p]) ^ (k + 2) * x, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, zero_pow two_ne_zero]
  · rwa [pow_one]
  · exact h₂
  · rw [show (2 * k + 2 + 4) / 2 = k + 2 + 1 by omega]
    convert w708210 hx₁ using 1
    rw [hα]
    ring
  · rw [show (2 * k + 2 + 5) / 2 = k + 3 by omega]
    refine dvd_sub h₄ ?_
    rw [show k + 3 = k + 2 + 1 by omega, pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) h₁
  · rw [show 2 * k + 2 + 3 = 2 * k + 4 + 1 by omega]
    convert (w708210 hx₂).neg_right using 1
    rw [hα, hγ]
    ring
  · exact h₂'

private theorem w081467 (hq : w552312) {W : WeierstrassCurve ℤ_[p]}
    {m : ℕ} (hW : w213565 W (2 * m + 2))
    (hd : (p : ℤ_[p]) ^ (2 * m + 7) ∣ W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) :
    ∃ W' : WeierstrassCurve ℤ_[p], w411796 W W' ∧ w213565 W' (2 * m + 3) := by
  obtain ⟨⟨h₁, ⟨β, hβ⟩, h₃, ⟨δ, hδ⟩, ⟨γ, hγ⟩⟩, h₂'⟩ := hW
  rw [show (2 * m + 2 + 4) / 2 = m + 3 by omega] at h₃
  rw [show (2 * m + 2 + 5) / 2 = m + 3 by omega] at hδ
  rw [pow_one] at h₁ hβ
  have w746267 : ¬ (p : ℤ_[p]) ∣ β := fun h ↦ h₂' (hβ ▸ pow_two (p : ℤ_[p]) ▸ mul_dvd_mul_left _ h)
  have hd' : W.a₄ ^ 2 - 4 * W.a₂ * W.a₆ = (p : ℤ_[p]) ^ (2 * m + 6) * (δ ^ 2 - 4 * β * γ) := by
    rw [hβ, hδ, hγ]
    ring
  rw [hd'] at hd
  obtain ⟨x, hx₁, hx₂⟩ := hq p β δ γ w746267 (w040585 hd)
  have hp : (p : ℤ_[p]) ∣ (p : ℤ_[p]) ^ (m + 1) := dvd_pow_self _ (Nat.succ_ne_zero m)
  refine ⟨_, ⟨(p : ℤ_[p]) ^ (m + 2) * x, 0, 0, rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
      variableChange_a₆, Units.val_one, inv_one, one_pow, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, zero_pow two_ne_zero]
  · rwa [pow_one]
  · rw [pow_one, hβ, show (p : ℤ_[p]) * β + 3 * ((p : ℤ_[p]) ^ (m + 2) * x) =
      p * (β + 3 * (p : ℤ_[p]) ^ (m + 1) * x) by ring]
    exact dvd_mul_right _ _
  · rw [show (2 * m + 3 + 4) / 2 = m + 3 by omega]
    refine dvd_add h₃ ?_
    rw [show m + 3 = m + 2 + 1 by omega, pow_succ]
    exact mul_dvd_mul (dvd_mul_right _ _) h₁
  · rw [show (2 * m + 3 + 5) / 2 = m + 3 + 1 by omega]
    convert w708210 (dvd_add hx₁ (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hp 3) (x ^ 2))) using 1
    rw [hβ, hδ]
    ring
  · rw [show 2 * m + 3 + 3 = 2 * m + 5 + 1 by omega]
    convert w708210 (dvd_add hx₂ (dvd_mul_of_dvd_left hp (x ^ 3))) using 1
    rw [hβ, hδ, hγ]
    ring
  · intro h
    refine h₂' ((dvd_add_left (dvd_mul_of_dvd_right ?_ 3)).mp h)
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) x

theorem w842119 : w765235 := by
  intro hq p _ W n hn hW w132038
  unfold w195938 at w132038
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.not_odd_iff_even.mpr (even_two_mul _), ite_false, not_not] at w132038
    rw [show 2 * (m + 1) = 2 * m + 2 by ring] at hW w132038 ⊢
    exact w081467 hq hW w132038
  · simp only [odd_two_mul_add_one k, ite_true, not_not] at w132038
    exact w083252 hq hW w132038

end w387988.w007212
