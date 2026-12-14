module

public import P.M46548

@[expose] public section

namespace w387988

open w387988.w007212 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private theorem w251520 (hW : w022120 W 1 1 1 1 1) {x y : ℤ_[p]}
    (hxy : w138715 W x y) : (p : ℤ_[p]) ^ 2 ∣ W.a₆ := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, -⟩ := hW
  obtain ⟨he, ⟨x, rfl⟩, ⟨y, rfl⟩⟩ := hxy
  rw [Affine.equation_iff, show W.toAffine.a₆ = W.a₆ from rfl, h₁, h₂, h₃, h₄] at he
  exact Dvd.intro (y ^ 2 + p * a₁ * x * y + a₃ * y - p * x ^ 3 - p * a₂ * x ^ 2 - a₄ * x)
    (by linear_combination he)

private theorem w476700 (hW : w022120 W 1 1 1 1 1)
    (h₆ : (p : ℤ_[p]) ^ 2 ∣ W.a₆) : (p : ℤ_[p]) ^ 3 ∣ W.b₈ + W.a₄ ^ 2 := by
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, ⟨a₄, h₄⟩, -⟩ := hW
  obtain ⟨a₆, h₆⟩ := h₆
  rw [b₈, h₁, h₂, h₃, h₄, h₆]
  exact Dvd.intro (p * a₁ ^ 2 * a₆ + 4 * a₂ * a₆ - a₁ * a₃ * a₄ + a₂ * a₃ ^ 2) (by ring)

private theorem w076534 {a : ℤ_[p]} (ha : (p : ℤ_[p]) ∣ a)
    (h : (p : ℤ_[p]) ^ 3 ∣ a ^ 2) : (p : ℤ_[p]) ^ 2 ∣ a := by
  obtain ⟨b, rfl⟩ := ha
  have hp : (p : ℤ_[p]) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hb : (p : ℤ_[p]) ∣ b ^ 2 := by
    rw [show (p : ℤ_[p]) ^ 3 = p ^ 2 * p by ring, mul_pow] at h
    exact (mul_dvd_mul_iff_left hp).1 h
  obtain ⟨c, rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow hb
  exact Dvd.intro c (by ring)

private theorem w621874 (hW : w022120 W 1 1 1 1 1)
    (h : w727919 W .w832021) : w253652 W Set.univ := by
  obtain ⟨-, h₆, h₈⟩ := h
  have h₄ : ¬ (p : ℤ_[p]) ^ 2 ∣ W.a₄ := fun h₄ ↦ h₈ <| by
    have w677435 : (p : ℤ_[p]) ^ 3 ∣ W.a₄ ^ 2 :=
      (pow_dvd_pow _ (by norm_num : 3 ≤ 4)).trans
        (by simpa [← pow_mul] using pow_dvd_pow_of_dvd h₄ 2)
    simpa using dvd_sub (w476700 hW h₆) w677435
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -, -⟩ := hW
  rintro - - - - ⟨-, ⟨x₁, rfl⟩, ⟨y₁, rfl⟩⟩ ⟨-, ⟨x₂, rfl⟩, ⟨y₂, rfl⟩⟩ - -
  refine ⟨1, ?_, fun hN ↦ h₄ ?_⟩
  · rw [h₁, h₃]
    exact Dvd.intro (y₁ + y₂ + p * a₁ * x₁ + a₃) (by ring)
  · obtain ⟨N, hN⟩ := hN
    rw [h₁, h₂] at hN
    exact Dvd.intro (N - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a₂ * (x₁ + x₂) - a₁ * y₂))
      (by linear_combination -hN)

private theorem w030073 (hW : w022120 W 1 1 1 1 1)
    (h : w727919 W .w312668) : w357816 W Set.univ := by
  obtain ⟨-, h₆, h₈, w788767⟩ := h
  have h₄ : (p : ℤ_[p]) ^ 2 ∣ W.a₄ := w076534 (by simpa using hW.2.2.2.1)
    (by simpa using dvd_sub (w476700 hW h₆) h₈)
  obtain ⟨⟨a₁, h₁⟩, ⟨a₂, h₂⟩, ⟨a₃, h₃⟩, -, -⟩ := hW
  obtain ⟨a₄, h₄⟩ := h₄
  refine ⟨1, fun x y ⟨he, hx, hy⟩ _ ↦ ⟨by simpa using hx, fun hF ↦ w788767 ?_⟩⟩
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨F, hF⟩ := hF
  rw [Affine.equation_iff, show W.toAffine.a₆ = W.a₆ from rfl, h₁, h₂, h₃, h₄] at he
  rw [h₁, h₃] at hF
  rw [b₆, h₃]
  exact Dvd.intro
    (p * F ^ 2 - 4 * x ^ 3 - (p * a₁ ^ 2 + 4 * a₂) * x ^ 2 - 2 * (2 * a₄ + a₁ * a₃) * x)
    (by linear_combination 4 * he - (2 * (p * y) + p * a₁ * (p * x) + p * a₃ + p ^ 2 * F) * hF)

theorem w155759 : w350436 := by
  intro p _ W hW
  refine ⟨fun h ↦ ⟨[], [], by simp, by simp, fun x y hxy ↦ ?_, by simp⟩,
    fun h ↦ ⟨[Set.univ], [], by simpa using w621874 hW h, by simp,
      fun _ _ _ ↦ .inl ⟨_, List.mem_singleton_self _, trivial⟩, by simp⟩,
    fun h ↦ ⟨[], [Set.univ], by simp, by simpa using w030073 hW h,
      fun _ _ _ ↦ .inr ⟨_, List.mem_singleton_self _, trivial⟩, by simp⟩⟩
  exact (h.2 (w251520 hW hxy)).elim

end w387988
