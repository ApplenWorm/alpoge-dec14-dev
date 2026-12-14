import P.M58304
import P.M96394
set_option autoImplicit false
noncomputable section
namespace w810138.w645496
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w434455 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ w299695.E 13 R₀ ∧
  ∀ (𝔩 : Lie g) τ, w496948 𝔩 τ →
  (∀ N, v354052 c τ → v699124 (v512875 𝔩) N → w230523.v721114 (v512875 𝔩) ((N + 2) ^ κ)) ∧
  ∀ X : ℝ, 0 ≤ X → w230523.v721114 (v512875 𝔩) X → ∃ N : ℕ, v699124 (v512875 𝔩) N ∧ (N : ℝ) ≤ (X + 2) ^ κ
def w065675 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ w299695.E 14 R₀ ∧
  ∀ (𝔩 : Lie g) τ (N : ℕ) (X : ℝ), v354052 c τ → v212767 𝔩 τ →
  v699124 (v512875 𝔩) N → N ≤ X → w230523.v721114 (w230523.w707904 (-w040329 τ)) X → ∃ N', w632472 τ N' ∧ (N' : ℝ) ≤ (X + 2) ^ κ
def w790942 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ C : ℝ, C ≤ w299695.E 12 R₀ ∧
  ∀ (𝔫 𝔷 : Lie g) τ τ' (γ : w467740 g) D v, v354052 c τ → w496948 𝔫 τ →
  w496948 𝔷 τ → (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) → τ' ∈ v460018 𝔫 τ → v354052 c (v089970 γ.1 τ') → v547096 𝔷 D v →
  ∀ a b i j, |((γ.1 * v987712 v (single a b 1) * γ⁻¹.1) i j : ℝ)| ≤ C * D ^ 2
def w753392 : Prop := ∀ g (c : ℝ), 0 < c → ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c⁻¹ ≤ (R₀ : ℝ) → ∃ κ : ℕ, κ ≤ w299695.E 15 R₀ ∧
  ∀ (τ : w300491 g) (X Y : ℕ), v354052 c τ → ∃ S : Finset (w300491 g),
  S.card ≤ (X + Y + 2) ^ κ ∧ ∀ 𝔫 t τ' (γ : w467740 g), v970510 𝔫 τ → v699124 (v512875 𝔫) X → τ' ∈ v460018 𝔫 τ → w290982 𝔫 t τ' →
    |(t * t).trace| ≤ Y → v354052 c (v089970 γ.1 τ') → v089970 γ.1 τ' ∈ S
def w563075 : Prop := ∀ g M c 𝒯, Base g M c 𝒯 → 0 < M → ∀ R₀ : ℕ, w299695.w524132 R₀ → M ≤ R₀ → M ^ (2 * g) ≤ R₀ → ∃ C : ℕ, C ≤ w299695.E 1 R₀ ∧
  ∀ (τ : w300491 g) (k : w870640) (S : Finset (w300491 g)),
  FiniteDimensional ℚ k → ex (1 / (8 * M ^ 2)) ∈ k →
  (∀ σ, v050344 k σ → ∃ (τ' : w300491 g) (u : _) (γ : w467740 g), w180751 σ τ τ' u ∧ v089970 γ.1 τ' ∈ S) →
  ∃ k₁, w231743 M k₁ τ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (C * S.card)
def w365279 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ κ : ℕ, κ ≤ w299695.E 16 R₀ ∧
  ∀ (𝔫 : Lie g) τ τ₁ X N₁, w496948 𝔫 τ → 𝔫 ≤ v804134 τ → τ₁ ∈ v460018 𝔫 τ → v699124 (v512875 𝔫) X →
  w632472 τ₁ N₁ → ∃ N, w632472 τ N ∧ N ≤ (X + N₁ + 2) ^ κ

end w810138.w645496
