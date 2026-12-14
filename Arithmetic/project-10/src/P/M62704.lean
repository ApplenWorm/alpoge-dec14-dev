module
public import P.M46548

@[expose] public section

namespace w387988

open w007212 WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve ℤ_[p]}

private lemma w603419 {i₁ i₂ i₃ i₄ i₆ j₁ j₂ j₃ j₄ w099321 : ℕ}
    (hW : w022120 W i₁ i₂ i₃ i₄ i₆) (h₁ : j₁ ≤ i₁) (h₂ : j₂ ≤ i₂) (h₃ : j₃ ≤ i₃)
    (h₄ : j₄ ≤ i₄) (h₆ : w099321 ≤ i₆) : w022120 W j₁ j₂ j₃ j₄ w099321 :=
  ⟨(pow_dvd_pow _ h₁).trans hW.1, (pow_dvd_pow _ h₂).trans hW.2.1,
    (pow_dvd_pow _ h₃).trans hW.2.2.1, (pow_dvd_pow _ h₄).trans hW.2.2.2.1,
    (pow_dvd_pow _ h₆).trans hW.2.2.2.2⟩

private lemma w411426 (hD : w122489) (hW : w022120 W 1 2 2 3 4)
    {x y : ℤ_[p]} (h : w138715 W x y) : (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 2 ∣ y := by
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [w022120, w138715, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  obtain ⟨he, ⟨x', rfl⟩, -⟩ := h
  have hy : (p : ℤ_[p]) ^ (1 + 1) ∣ y :=
    hD p y (p * b₁ * (p * x') + p ^ 2 * b₃) 1 (Dvd.intro (b₁ * x' + b₃) (by ring))
      (Dvd.intro (x' ^ 3 + p * b₂ * x' ^ 2 + p * b₄ * x' + p * b₆) (by linear_combination -he))
  obtain ⟨Y, rfl⟩ := hy
  have hx : x' ^ 3 = p * (Y ^ 2 + b₁ * x' * Y + b₃ * Y - b₂ * x' ^ 2 - b₄ * x' - b₆) :=
    mul_left_cancel₀ (pow_ne_zero 3 PadicInt.prime_p.ne_zero) (by linear_combination -he)
  obtain ⟨x'', rfl⟩ := PadicInt.prime_p.dvd_of_dvd_pow (Dvd.intro _ hx.symm)
  exact ⟨Dvd.intro x'' (by ring), dvd_mul_right _ _⟩

private lemma w732934 (hD : w122489)
    (hW : w022120 W 1 2 3 3 5) {x y : ℤ_[p]} (h : w138715 W x y) :
    (p : ℤ_[p]) ^ 2 ∣ x ∧ (p : ℤ_[p]) ^ 3 ∣ y := by
  obtain ⟨⟨X, rfl⟩, -⟩ :=
    w411426 hD (w603419 hW le_rfl le_rfl (by norm_num)
      le_rfl (by norm_num)) h
  refine ⟨dvd_mul_right _ _, ?_⟩
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [w022120, w138715, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩ := hW
  exact hD p y (p * b₁ * (p ^ 2 * X) + p ^ 3 * b₃) 2 (Dvd.intro (b₁ * X + b₃) (by ring))
    (Dvd.intro (p * X ^ 3 + p * b₂ * X ^ 2 + b₄ * X + b₆) (by linear_combination -h.1))

private lemma w275774 (hD : w122489)
    (hW : w727919 W .w164508) : w357816 W Set.univ := by
  refine ⟨2, fun x y h _ => ⟨(w411426 hD hW.1 h).1, fun ⟨Z, w512847⟩ => hW.2 ?_⟩⟩
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := w411426 hD hW.1 h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [w727919, w022120, w138715, Affine.equation_iff, pow_one] at hW h w512847
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, -⟩ := hW
  refine Dvd.intro (p * Z ^ 2 - 4 * p * X ^ 3 - p * b₁ ^ 2 * X ^ 2 - 4 * p * b₂ * X ^ 2 -
    2 * b₁ * b₃ * X - 4 * b₄ * X) ?_
  simp only [WeierstrassCurve.b₆]
  linear_combination 4 * h.1 -
    (2 * (p ^ 2 * Y) + p * b₁ * (p ^ 2 * X) + p ^ 2 * b₃ + p ^ (2 + 1) * Z) * w512847

private lemma w998933 (hD : w122489)
    (hW : w727919 W .w254273) : w253652 W Set.univ := by
  intro x₁ y₁ x₂ y₂ h₁ h₂ _ _
  obtain ⟨⟨X₁, rfl⟩, ⟨Y₁, rfl⟩⟩ := w732934 hD hW.1 h₁
  obtain ⟨⟨X₂, rfl⟩, ⟨Y₂, rfl⟩⟩ := w732934 hD hW.1 h₂
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [w727919, w022120, pow_one] at hW ⊢
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, -⟩, ha⟩ := hW
  refine ⟨3, Dvd.intro (Y₁ + Y₂ + b₁ * X₁ + b₃) (by ring), fun ⟨Z, w512847⟩ => ha ?_⟩
  exact Dvd.intro (Z - X₁ ^ 2 - X₁ * X₂ - X₂ ^ 2 - b₂ * (X₁ + X₂) + b₁ * Y₂)
    (by linear_combination -w512847)

private lemma w877646 (hD : w122489)
    (hW : w727919 W .w977806) {x y : ℤ_[p]} : ¬ w138715 W x y := by
  intro h
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := w732934 hD
    (w603419 hW.1 le_rfl le_rfl le_rfl (by norm_num) le_rfl) h
  obtain ⟨a₁, a₂, a₃, a₄, a₆⟩ := W
  simp only [w727919, w022120, w138715, Affine.equation_iff, pow_one] at hW h
  obtain ⟨⟨⟨b₁, rfl⟩, ⟨b₂, rfl⟩, ⟨b₃, rfl⟩, ⟨b₄, rfl⟩, ⟨b₆, rfl⟩⟩, ha⟩ := hW
  exact ha (Dvd.intro (Y ^ 2 + b₁ * X * Y + b₃ * Y - X ^ 3 - b₂ * X ^ 2 - b₄ * X)
    (by linear_combination h.1))

theorem w395641 : w904368 := by
  intro hD p _ W
  refine ⟨fun h => ⟨[], [Set.univ], by simp, ?_, fun _ _ _ => Or.inr ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[Set.univ], [], ?_, by simp, fun _ _ _ => Or.inl ⟨Set.univ, by simp⟩, by simp⟩,
    fun h => ⟨[], [], by simp, by simp, fun _ _ hc => (w877646 hD h hc).elim,
      by simp⟩⟩
  · simpa using w275774 hD h
  · simpa using w998933 hD h

end w387988
