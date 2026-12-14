import P.M52385

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w654877 {κ : Type} [Fintype κ] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ) : Prop :=
  Q.IsSymm ∧ (∀ i, 0 < χ i) ∧ (∀ i j, c * |Q i j| ≤ χ i) ∧
    ∀ m : κ → ℝ, c * ∑ i, χ i * m i ^ 2 ≤ m ⬝ᵥ Q *ᵥ m
def w163463 {κ : Type} (A : Matrix κ κ ℤ) : Matrix κ κ ℝ := A.map (Int.cast : ℤ → ℝ)
def w893002 (τ : w300491 g) : ℝ := ∑ i, (τ i i).im
def w537560 (X Y : Set (w300491 g)) : Set (Set (w300491 g)) :=
  {Z | (∃ γ : w467740 g, Z = v089970 γ.1 '' X) ∧ (Z ∩ Y).Nonempty}

def v532899 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ), w654877 c Q χ → Q.PosDef ∧ w654877 c' Q⁻¹ fun i => (χ i)⁻¹
def w649985 : Prop := ∀ (κ : Type) [Fintype κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ v : κ → ℝ) (T ν : ℝ), w654877 c Q χ → 0 < T → v ⬝ᵥ Q *ᵥ v ≤ ν →
    (∀ i, T * χ i < 1 → (Q *ᵥ v) i = 0) → ∀ i, v i ^ 2 ≤ C * ν * T
def w831177 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (c : ℝ) (Q : Matrix κ κ ℝ) (χ : κ → ℝ),
  0 < c → w654877 c Q χ → (∀ c', 0 < c' → c' ≤ c → w654877 c' Q χ) ∧
  ∀ (Q' : Matrix κ' κ' ℝ) (χ' : κ' → ℝ), w654877 c Q' χ' →
    w654877 (c ^ 2) (kroneckerMap (· * ·) Q Q') (fun p => χ p.1 * χ' p.2) ∧
    w654877 c (fromBlocks Q 0 0 Q') (Sum.elim χ χ')
def w005260 : Prop := ∀ g (c : ℝ), 0 < c → ∃ c' : ℝ, 0 < c' ∧ ∀ τ : w300491 g, v354052 c τ →
  w654877 c' (w814766 τ) (Sum.elim (fun i => ((τ i i).im)⁻¹) fun i => (τ i i).im) ∧
  ∀ i j, c' * |(w040329 τ + v509967 (τ.map im)) i j| ≤ 1
def w672972 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ), 0 < c → ∃ C : ℝ,
  ∀ (Q : Matrix κ κ ℝ) (χ : κ → ℝ) (ν : ℝ) (𝒜 : Set (Matrix κ κ ℤ)), w654877 c Q χ → 0 < ν →
    (∀ A ∈ 𝒜, ((w163463 A)ᵀ * Q * w163463 A * Q⁻¹).trace ≤ ν) →
    ∀ A ∈ 𝒜, Q⁻¹ * (w163463 A)ᵀ * Q ∈ Submodule.span ℝ (w163463 '' 𝒜) → ∀ i j, |(A i j : ℝ)| ≤ C * ν
def w546768 : Prop := v804937 → w556393 → w311857 → v532899 → w831177 → w005260 → w672972 → w112019
def w736679 : Prop := ∀ g (c : ℝ), 0 < c → {γ : w467740 g | ∃ τ, v354052 c τ ∧ v354052 c (v089970 γ.1 τ)}.Finite
def w526792 : Prop := ∀ g, (∀ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm → ∃ γ : w467740 g, ∀ τ,
    v089970 γ.1 τ = τ + B.map (Int.cast : ℤ → ℂ) ∧ den γ.1 τ = 1) ∧
  (∀ (c c' : ℝ) (τ : w300491 g), 0 < c' → c' ≤ c → v354052 c τ → v354052 c' τ) ∧
  (∀ c R : ℝ, 0 < c → IsCompact {τ : w300491 g | v354052 c τ ∧ w893002 τ ≤ R}) ∧
  (∀ K ⊆ w499241 g, IsCompact K → ∃ (c : ℝ) (G : Finset (w467740 g)), 0 < c ∧
    ∀ τ ∈ K, ∃ γ ∈ G, v354052 c (v089970 γ.1 τ)) ∧
  ∀ τ ∈ w499241 g, ∃ O K : Set (w300491 g), IsOpen O ∧ τ ∈ O ∧ IsCompact K ∧ K ⊆ w499241 g ∧ O ∩ w499241 g ⊆ K
def w298796 : Prop := ∀ g (c : ℝ) (N : ℕ), 0 < c →
  {𝔩 : Lie g | v699124 (𝔩 : Set (v460876 g ℚ)) N ∧ ∃ τ, v354052 c τ ∧ w496948 𝔩 τ}.Finite
def w983214 : Prop := ∀ g (𝔩 : Lie g) τ₀ (z : v460876 g ℝ), w496948 𝔩 τ₀ → (∀ A ∈ 𝔩, z * toR A = toR A * z) →
  (∀ A ∈ 𝔩, (w814766 τ₀)⁻¹ * zᵀ * w814766 τ₀ * toR A = toR A * ((w814766 τ₀)⁻¹ * zᵀ * w814766 τ₀)) ∧
  ∀ τ ∈ v460018 𝔩 τ₀, (w814766 τ)⁻¹ * zᵀ * w814766 τ = (w814766 τ₀)⁻¹ * zᵀ * w814766 τ₀
def w194522 : Prop := ∀ g (c : ℝ) (𝔩 : Lie g) τ₀, 0 < c → w496948 𝔩 τ₀ → (w537560 (v460018 𝔩 τ₀) {τ | v354052 c τ}).Finite
def w410663 : Prop := ∀ g (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ →
  (∀ K ⊆ w499241 g, IsCompact K → (w537560 (v460018 𝔩 τ₀) K).Finite) ∧ ∀ Γ : Subgroup (w467740 g),
  (∀ τ ∈ w499241 g, τ ∈ closure (w059429 Γ (v460018 𝔩 τ₀)) → τ ∈ w059429 Γ (v460018 𝔩 τ₀)) ∧
  (∀ w431854 τ', w496948 w431854 τ' → v460018 w431854 τ' ⊆ w059429 Γ (v460018 𝔩 τ₀) → ∃ γ ∈ Γ, v460018 w431854 τ' ⊆ v089970 γ.1 '' v460018 𝔩 τ₀)
def w078834 : Prop := ∀ g (𝔩 : Lie g) τ₀ (O : Set (w300491 g)), w496948 𝔩 τ₀ → IsOpen O → (O ∩ v460018 𝔩 τ₀).Nonempty →
  ∃ O' ⊆ O, IsOpen O' ∧ (O' ∩ v460018 𝔩 τ₀).Nonempty ∧ ∀ τ ∈ O' ∩ v460018 𝔩 τ₀, ∀ γ : w467740 g,
    v089970 γ.1 τ ∈ v460018 𝔩 τ₀ → v089970 γ.1 '' v460018 𝔩 τ₀ = v460018 𝔩 τ₀

end w810138
