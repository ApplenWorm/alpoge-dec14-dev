import P.M92201

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 MvPolynomial NumberField v896959

def w878352 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (τ : ι → ℝ)
    (U V : Fin s → 𝓞 F), 0 < J → Real.log (9 * w281795 F) ≤ J / 4 →
    (∀ l, w168457 (z l) ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j : Fin s, w168457 (U j) ≤ w168457 (z (u j)) + Real.log (9 * w281795 F) ∧
      w168457 (V j) ≤ w168457 (z (u j)) + Real.log (9 * w281795 F)) →
    ∀ l, w168457 (w751433 z U V l) ≤ w418742 τ l * (2 * J) ∧ w418742 τ l ≤ 1 / 4

def w455984 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) (s k Q Q' : ℕ) (J : ℝ) (z : ι → 𝓞 F)
    (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (U V m : Fin s → 𝓞 F), 1 ≤ k → Q' ≤ Q → 0 < J →
    (∀ i, w837088 k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j : Fin s, m j * z (u j) = U j * V j ∧ (Q' : ℝ) * w168457 (m j) ≤ 2 * J) →
    ∀ i, w837088 (w368313 k) Q' (2 * J) (w170455 ρ u m i) ∧ eval (w751433 z U V) (w170455 ρ u m i) = 0

def w792571 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s k : ℕ) (J : ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (g : ℕ → ℕ)
    (γ : ℕ → ℝ) (M : 𝓞 F) (U V m : Fin s → 𝓞 F), 1 ≤ k → s ≤ k → 0 < J →
    k * Real.log (9 * w281795 F ^ 2) ≤ J →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (z (u j)) / J)) →
    M ≠ 0 → w370835 M ≤ k * J →
    (∀ j : Fin s, m j ≠ 0 ∧ (∀ φ : F →+* ℂ, house (U j : F) ≤ 3 * ‖φ (U j)‖) ∧
      w370835 (z (u j)) ≤ w370835 (U j) ∧ w370835 (m j) ≤ Real.log (9 * w281795 F ^ 2)) →
    (∀ j < s, g j ≤ w368313 k ∧
      (∀ φ : F →+* ℂ, house ((w751433 z U V (w903972 u s j) : 𝓞 F) : F) ≤
        3 * ‖φ ((w751433 z U V (w903972 u s j) : 𝓞 F) : F)‖) ∧
      0 ≤ γ j / 2 ∧ γ j / 2 + 1 / (w368313 k : ℝ) ≤ g j * (w370835 (w751433 z U V (w903972 u s j)) / (2 * J))) ∧
    M * ∏ j, m j ≠ 0 ∧ w370835 (M * ∏ j, m j) ≤ (w368313 k : ℝ) * (2 * J)

end w439130.w906888.w735106.v105787
