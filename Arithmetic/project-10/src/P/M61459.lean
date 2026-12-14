module
public import P.M20256

@[expose] public section

namespace w387988

open PowerSeries WeierstrassCurve

private theorem w466286 {R : Type} [CommRing R] (b₁ b₂ b₃ b₄ b₆ t₁ t₂ t₃ w₁ w₂ l n : R)
    (hw₁ : w₁ = l * t₁ + n) (hw₂ : w₂ = l * t₂ + n)
    (h₁ : w₁ = t₁ ^ 3 + b₁ * t₁ * w₁ + b₂ * t₁ ^ 2 * w₁ + b₃ * w₁ ^ 2 + b₄ * t₁ * w₁ ^ 2 +
      b₆ * w₁ ^ 3)
    (hl : t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + b₁ * w₁ + b₂ * (t₁ + t₂) * w₁ + b₄ * w₁ ^ 2 +
      l * (b₁ * t₂ + b₂ * t₂ ^ 2 + b₃ * (w₁ + w₂) + b₄ * t₂ * (w₁ + w₂) +
        b₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) - 1) = 0)
    (h₃ : b₁ * l + b₂ * n + b₃ * l ^ 2 + 2 * b₄ * l * n + 3 * b₆ * l ^ 2 * n =
      -(1 + b₂ * l + b₄ * l ^ 2 + b₆ * l ^ 3) * (t₁ + t₂ + t₃)) :
    (b₁ * n + 2 * b₃ * l * n + b₄ * n ^ 2 + 3 * b₆ * l * n ^ 2 - l =
      (1 + b₂ * l + b₄ * l ^ 2 + b₆ * l ^ 3) * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃)) ∧
    (b₃ * n ^ 2 + b₆ * n ^ 3 - n = -(1 + b₂ * l + b₄ * l ^ 2 + b₆ * l ^ 3) * (t₁ * t₂ * t₃)) ∧
    l * t₃ + n = t₃ ^ 3 + b₁ * t₃ * (l * t₃ + n) + b₂ * t₃ ^ 2 * (l * t₃ + n) +
      b₃ * (l * t₃ + n) ^ 2 + b₄ * t₃ * (l * t₃ + n) ^ 2 + b₆ * (l * t₃ + n) ^ 3 := by
  subst hw₁ hw₂
  have e₂ : b₁ * n + 2 * b₃ * l * n + b₄ * n ^ 2 + 3 * b₆ * l * n ^ 2 - l =
      (1 + b₂ * l + b₄ * l ^ 2 + b₆ * l ^ 3) * (t₁ * t₂ + t₁ * t₃ + t₂ * t₃) := by
    linear_combination hl - (t₁ + t₂) * h₃
  have e₃ : b₃ * n ^ 2 + b₆ * n ^ 3 - n =
      -(1 + b₂ * l + b₄ * l ^ 2 + b₆ * l ^ 3) * (t₁ * t₂ * t₃) := by
    linear_combination -h₁ - t₁ * hl + t₁ * t₂ * h₃
  exact ⟨e₂, e₃, by linear_combination -t₃ ^ 2 * h₃ - t₃ * e₂ - e₃⟩

theorem w290461 : w150467 := by
  intro A _ W P Q hP hQ
  rcases P with ⟨t₁, w₁⟩
  rcases Q with ⟨t₂, w₂⟩
  obtain ⟨hP₁, hP₂, hPe⟩ : constantCoeff t₁ = 0 ∧ constantCoeff w₁ = 0 ∧
      w₁ = t₁ ^ 3 + C W.a₁ * t₁ * w₁ + C W.a₂ * t₁ ^ 2 * w₁ + C W.a₃ * w₁ ^ 2 +
        C W.a₄ * t₁ * w₁ ^ 2 + C W.a₆ * w₁ ^ 3 := hP
  obtain ⟨hQ₁, hQ₂, hQe⟩ : constantCoeff t₂ = 0 ∧ constantCoeff w₂ = 0 ∧
      w₂ = t₂ ^ 3 + C W.a₁ * t₂ * w₂ + C W.a₂ * t₂ ^ 2 * w₂ + C W.a₃ * w₂ ^ 2 +
        C W.a₄ * t₂ * w₂ ^ 2 + C W.a₆ * w₂ ^ 3 := hQ
  obtain ⟨g, hg⟩ : ∃ g, g = t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + C W.a₁ * w₁ +
      C W.a₂ * (t₁ + t₂) * w₁ + C W.a₄ * w₁ ^ 2 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = C W.a₁ * t₂ + C W.a₂ * t₂ ^ 2 + C W.a₃ * (w₁ + w₂) +
      C W.a₄ * t₂ * (w₁ + w₂) + C W.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) - 1 := ⟨_, rfl⟩
  have w407711 : constantCoeff u = ((-1 : Aˣ) : A) := by simp [hu, hP₂, hQ₁, hQ₂]
  have huv := mul_invOfUnit u (-1) w407711
  obtain ⟨v, w573381⟩ : ∃ v, v = invOfUnit u (-1) := ⟨_, rfl⟩
  rw [← w573381] at huv
  obtain ⟨l, hl⟩ : ∃ l, l = -g * v := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = w₁ - l * t₁ := ⟨_, rfl⟩
  have hl₀ : constantCoeff l = 0 := by simp [hl, hg, hP₁, hP₂, hQ₁]
  have hn₀ : constantCoeff n = 0 := by simp [hn, hP₁, hP₂]
  have hlg : g + l * u = 0 := by linear_combination u * hl - g * huv
  rw [hg, hu] at hlg
  have hw₁ : w₁ = l * t₁ + n := by linear_combination -hn
  have hw₂ : w₂ = l * t₂ + n := by
    linear_combination v * (hPe - hQe + (w₂ - w₁) * hu - (t₁ - t₂) * hg) + (w₁ - w₂) * huv +
      (t₁ - t₂) * hl - hn
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = 1 + C W.a₂ * l + C W.a₄ * l ^ 2 + C W.a₆ * l ^ 3 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = C W.a₁ * l + C W.a₂ * n + C W.a₃ * l ^ 2 + 2 * C W.a₄ * l * n +
      3 * C W.a₆ * l ^ 2 * n := ⟨_, rfl⟩
  have w230456 : constantCoeff c₃ = ((1 : Aˣ) : A) := by simp [hc₃, hl₀]
  have w144612 := mul_invOfUnit c₃ 1 w230456
  obtain ⟨v₃, w738076⟩ : ∃ v₃, v₃ = invOfUnit c₃ 1 := ⟨_, rfl⟩
  rw [← w738076] at w144612
  obtain ⟨t₃, ht₃⟩ : ∃ t₃, t₃ = -c₂ * v₃ - t₁ - t₂ := ⟨_, rfl⟩
  have h₃ : c₂ = -c₃ * (t₁ + t₂ + t₃) := by linear_combination c₃ * ht₃ - c₂ * w144612
  have w670422 : constantCoeff t₃ = 0 := by simp [ht₃, hc₂, hl₀, hn₀, hP₁, hQ₁]
  rw [hc₂, hc₃] at h₃
  obtain ⟨e₂, e₃, e₄⟩ := w466286 (C W.a₁) (C W.a₂) (C W.a₃) (C W.a₄) (C W.a₆) t₁ t₂ t₃ w₁ w₂
    l n hw₁ hw₂ hPe hlg h₃
  refine ⟨(t₃, l * t₃ + n), ⟨w670422, ?_, e₄⟩, l, n, hl₀, hw₁, hw₂, rfl, h₃, e₂, e₃⟩
  simp [w670422, hn₀]

end w387988
