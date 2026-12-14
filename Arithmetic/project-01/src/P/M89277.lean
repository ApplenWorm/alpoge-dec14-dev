import P.M58304
import P.M33543
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w032418 : Prop := ∀ (p : Type) [Fintype p], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card p ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ B : ℝ, 2 ≤ B →
  (∀ (n : ℕ) (x : Fin n → p → ℤ), (∀ i a, |(x i a : ℝ)| ≤ B) → LinearIndependent ℝ (fun i a => (x i a : ℝ)) →
    ∀ (t : Fin n → ℝ) (μ : ℝ), (∀ a, |∑ i, t i * x i a| ≤ μ) → ∀ i, |t i| ≤ B ^ c * μ) ∧
  ∀ s : Set (p → ℤ), (∀ x ∈ s, ∀ a, |(x a : ℝ)| ≤ B) → ∃ Δ : ℕ, 0 < Δ ∧ (Δ : ℝ) ≤ B ^ c ∧
    ∀ z, w729349 z ∈ Submodule.span ℚ (w729349 '' s) → (Δ : ℤ) • z ∈ Submodule.span ℤ s
def w371646 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (G : Type) [Group G] (y : G → w662671 g ℤ) (A : Set G) (K : ℕ) (B : ℝ),
  Submonoid.closure A = ⊤ → w619806 y → 2 ≤ B → (∀ k γ, v968609 A k γ → w488775 (B ^ (k + 1)) (y γ)) →
  ∃ w219439 : ℕ, 0 < w219439 ∧ (w219439 : ℝ) ≤ B ^ (K + 2) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ w219439 → ∀ φ : w662671 g ℤ →+ w662671 g ℤ,
    (∀ γ, w385141 l (φ (y γ))) ∨ w046834 K c fun γ => w385141 l (φ (y γ))
def w254092 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (G : Type) [Group G] (σ σ' : G →* w467740 g) (A : Set G) (y : w662671 g ℤ) (B : ℝ), 2 ≤ B →
  w488775 B y → (∀ a ∈ A, w488775 B (σ a).1 ∧ w488775 B (σ a)⁻¹.1 ∧ w488775 B (σ' a).1 ∧ w488775 B (σ' a)⁻¹.1) →
  (∀ k γ, v968609 A k γ → w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) ∧ w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ)) ∧
    w488775 ((B ^ c) ^ (k + 1)) (w416691 (σ γ)⁻¹)) ∧
  ∃ (n : ℕ) (w : Fin n → G), n ≤ c ∧ (∀ i, v968609 A c (w i)) ∧
    LinearIndependent ℝ (fun i => w678029 (w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹)) ∧ ∀ γ ∈ Submonoid.closure A,
      w678029 (w416691 (σ γ) * y * w416691 (σ' γ)⁻¹) ∈ w869456 (Set.range fun i => w416691 (σ (w i)) * y * w416691 (σ' (w i))⁻¹)
def w083803 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ w299695.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ w499241 g, ∃ H : w662671 g ℝ, H.PosDef ∧
  (∀ y z, w067630 y (w179415 (w040329 τ) z) = (y * H⁻¹ * zᵀ * H).trace) ∧ (∀ B, w488775 B (w040329 τ) → w488775 (B ^ 2) H ∧ w488775 (B ^ 2) H⁻¹) ∧
  ∀ A B : v460876 g ℝ, (fun p : w613553 g × w613553 g => A p.1 p.2) ⬝ᵥ H *ᵥ (fun p => B p.1 p.2) =
    (Aᵀ * J (Fin g) ℝ * w040329 τ * B * w040329 τ * J (Fin g) ℝ).trace
def w797926 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ w299695.E 2 R₀ ∧
  1 ≤ C ∧ ∀ (𝔩 : Lie g) τ N v, w496948 𝔩 τ → v547096 𝔩 N v → w387423 (w040329 τ) (w040329 τ) (w678029 v) = 0 ∧
  (∀ y, w067630 (y * w678029 v - w678029 v * y) (w179415 (w040329 τ) (y * w678029 v - w678029 v * y)) ≤ 4 * N ^ 2 * w067630 y (w179415 (w040329 τ) y)) ∧
  (∀ B, 1 ≤ B → w488775 B (w040329 τ) → w488775 (C * N * B ^ 4) v) ∧ (∀ x, w387423 x x (w678029 v) = 0 → x ∈ w398963 𝔩.normalizer) ∧
  ∀ (α : w467740 g) w431854, w773707 (v886128 α.1) 𝔩 w431854 → v547096 w431854 N (w416691 α * v * w416691 α⁻¹)
def w356060 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 3 R₀ ∧
  ∀ (𝔩 : Lie g) τ N v (n : ℕ) (x : Fin n → w662671 g ℤ) (B : ℝ), w496948 𝔩 τ → v547096 𝔩 N v →
  2 ≤ B → (N : ℝ) ≤ B → (∀ i, w488775 B (x i)) → LinearIndependent ℝ (fun i => w678029 (x i)) →
  Stab (w387423 (w040329 τ) (w040329 τ)) (Set.range x) → (∀ y ∈ w869456 (Set.range x), y * w678029 v = w678029 v * y) ∨
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l, (∀ i, w385141 l (x i * v - v * x i)) → l ∣ m
def w106253 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B : ℝ) b 𝔥 N v, w889322 ρ 𝒯 →
  Submonoid.closure A = ⊤ → 2 ≤ B → (∀ j, w681938 (ρ j) A B) → (fun _ => b) ∈ 𝒯 → ∀ s ∈ 𝒯, w496948 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ B → s true ≠ s false → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
    ∀ l (v' : w662671 g ℤ), (∀ γ, w385141 l (w416691 (ρ true γ * (ρ false γ)⁻¹) * v - v' * w416691 (ρ true γ * (ρ false γ)⁻¹))) → l ∣ m
def w890922 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 (A : Set G) (B : ℝ) (T : G) 𝔥 N v,
  w889322 ρ 𝒯 → Submonoid.closure A = ⊤ → 2 ≤ B → w681938 (ρ false) A B → w488775 B (w411305 ((ρ false T).1 - 1)) → ρ false T ≠ 1 →
  ((ρ false T).1 - 1) * ((ρ false T).1 - 1) = 0 → w238469 ((ρ false T).1 - 1) → ∀ s ∈ 𝒯, w496948 𝔥 (s false) →
  v547096 𝔥 N v → (N : ℝ) ≤ B → Core (ρ false) 𝔥 (s false) ∨ ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ l,
    (∀ γ, w385141 l (w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1) * v - v * w411305 ((ρ false (γ * T * γ⁻¹)).1 - 1))) → l ∣ m
def w756968 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (G : Type) [Group G] (ρ : Bool → G →* w467740 g) 𝒯 𝔥 w643958 (N : ℕ), w889322 ρ 𝒯 → ∀ s ∈ 𝒯,
  ∀ τ ∈ 𝒯, w261936 𝔥 (s false) → Core (ρ false) 𝔥 (s false) → w261936 w643958 (τ false) → v699124 (w643958 : Set (v460876 g ℚ)) N →
  w496948 w643958 (s false) → v721114 (s false) ((N + 2) ^ c)

end w810138.w527224
