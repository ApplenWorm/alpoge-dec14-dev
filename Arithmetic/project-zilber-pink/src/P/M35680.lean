import P.M58304
import P.M08948
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w180717 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ y : w662671 g ℝ, ∃ F : w541248 g → w662671 g ℂ, (∀ p q, Differentiable ℂ fun w => F w p q) ∧
  ∀ w ∈ w624951 g, (w387423 (w990159 w) (w990159 w) y = 0 → F w = 0) ∧ ∀ B μ : ℝ, 2 ≤ B → w488775 B (w990159 w) →
    (w488775 μ y → w488775 (B ^ c * μ) (F w)) ∧ (w488775 μ (F w) → w488775 (B ^ c * μ) ((w387423 (w990159 w) (w990159 w) ^ 2) y))
def w883992 : Prop := ∀ g c₀, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y Z : ℝ),
  w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → Y ≤ Z → ∃ (v : w662671 g ℤ) (P : Finset ℂ),
    Real.exp Z ≤ P.card ∧ w488775 (Real.exp (Z ^ c)) v ∧ ∀ t ∈ P, t ∈ closedBall a.c (a.R / 18) ∧
      ∃ τ ∈ 𝒯, τ false = sym (a.β t) ∧ ∃ 𝔥 N, w261936 𝔥 (τ false) ∧ v547096 𝔥 N v ∧ (N : ℝ) ≤ Z ^ c
def w457400 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B η : ℝ) (v : w662671 g ℤ),
  w889322 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → w681938 (ρ false) A B → w488775 B v → ∀ τ ∈ 𝒯, w488775 B (w040329 (τ false)) →
  w387423 (w040329 (τ false)) (w040329 (τ false)) (w678029 v) = 0 → η * B ^ c ≤ 1 → (∀ γ, v968609 A c γ →
    w488775 η ((w387423 (w040329 (v089970 (ρ false γ).1 (τ false))) (w040329 (v089970 (ρ false γ).1 (τ false))) ^ 2) (w678029 v))) →
  ∀ τ' ∈ 𝒯, w387423 (w040329 (τ' false)) (w040329 (τ' false)) (w678029 v) = 0
def w713470 : Prop := ∀ g c₀, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ),
  w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (τ₀ false)) → ∃ τ ∈ 𝒯, ∃ (𝔥 : Lie g) (N : ℕ), w261936 𝔥 (τ false) ∧
    v699124 (𝔥 : Set (v460876 g ℚ)) N ∧ (N : ℝ) ≤ Y ^ c ∧ ∀ τ' ∈ 𝒯, w496948 𝔥 (τ' false)
def w413465 : Prop := ∀ g c₀, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ) (α κ : w467740 g) b 𝔥 N v
  (K : ℕ), w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (v089970 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, w261936 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ Real.exp Y → b ∈ w499241 g → (fun j => cond j (v089970 κ.1 b) b) ∈ closure 𝒯 →
  Eqv (Real.exp Y) (τ₀ false) b → Eqv (Real.exp Y) (τ₀ true) (v089970 κ.1 b) → s true ≠ v089970 κ.1 (s false) →
  v721114 (s false) (Y ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 →
    ∀ v' : w662671 g ℤ, w046834 K c fun γ =>
      w385141 l (w416691 (ρ true γ * κ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * κ * (ρ false γ)⁻¹))
def w831189 : Prop := ∀ g c₀, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 6 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 A a τ₀ (Y : ℝ) (α : w467740 g) (T : G) 𝔥 N v
  (K : ℕ), w161820 c₀ ρ 𝒯 A a τ₀ Y → w488775 (Real.exp Y) (w040329 (v089970 α.1 (τ₀ false))) → ∀ s ∈ 𝒯, w261936 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ Real.exp Y → Eqv (Real.exp Y) (τ₀ false) (v089970 (ρ false T).1 (τ₀ false)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → w238469 ((ρ false T).1 - 1) →
  v721114 (s false) (Y ^ c) ∨ ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ Real.exp ((Y + K) ^ c) ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 →
    w046834 K c fun γ => w385141 l (w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1))

end w810138.w527224
