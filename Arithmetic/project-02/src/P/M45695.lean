import P.M47063

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module

def w836740 (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (n s k Q : ℕ) (J : ℝ) : Prop :=
  ∀ (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F), 4 * w399445 n F ≤ J →
    (∀ l, w399445 n F ≤ τ l * J ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ w370835 (w j) ≤ J / 4 ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (w370835 (w j) / J)) →
    M ≠ 0 → w370835 M ≤ k * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι ℤ),
      (∀ l, w780992 n (y l) ∧ e l * Real.log q ≤ τ l * J ∧ Q * (w168457 (y l) - e l * Real.log q) ≤ J) →
      (∀ i, v665907 k Q J (ρ i) ∧ aeval (fun l => (y l : F) / (q : F) ^ e l) (ρ i) = 0) →
      (∀ j < s, y (pl j) = w j) →
      ∃ (p : ℕ) (_ : Fact p.Prime) (σ : 𝓞 F →+* v608917 p), p ≠ q ∧ IsUnit (σ M) ∧ k < p ∧
        ∀ z : ι → v608917 p, (∀ l, (q : v608917 p) ^ e l * z l = σ (y l)) →
          w546075 p n s k z (fun i => MvPolynomial.map (Int.castRingHom (v608917 p)) (ρ i)) pl g τ γ

def w806389 (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ), Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → B k * (1 + Real.log (finrank ℚ F)) ^ E ≤ J → w836740 F ι κ n s k (B k) J

end w439130.Flat
