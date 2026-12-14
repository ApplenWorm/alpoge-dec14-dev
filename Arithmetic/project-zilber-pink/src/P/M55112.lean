import P.M21610
import P.M07519

set_option autoImplicit false
noncomputable section
namespace w810138
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w496424 (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, w496948 𝔩 τ →
  w989219 (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) ∧ dim (w500648 M) (w059429 (w006465 g M) (v460018 𝔩 τ)) = w457948 𝔩 τ
def w346320 (B : Set (w300491 g)) : Prop := ∀ M', ∀ f ∈ w500648 M', ∀ f' ∈ w500648 M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def w004646 (M : ℕ) (B : Set (w300491 g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ w500648 M', ∀ f' ∈ w500648 M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def v858877 (M : ℕ) (B : Set (w300491 g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → w467740 g),
    (∀ i, γ i ∈ w006465 g M ∧ ∀ τ ∈ B, v089970 (γ i).1 τ ∈ B) ∧ ∀ Y : v460876 g ℚ, w238469 Y →
      A * Y - Y * A = ∑ i, c i • (v886128 (γ i).1 * Y * v886128 (γ i)⁻¹.1 - Y)
def w089228 (g M : ℕ) : Prop := ∀ W : Set (w300491 g), w989219 (w500648 M) W →
  ∃ (B : Set (w300491 g)) (h : w300491 g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ w500648 M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ w059429 (w006465 g M) B) ∧ w346320 B ∧ (∀ τ ∈ B, v970510 𝔩 τ ∧ B ⊆ v460018 𝔩 τ) ∧ v858877 M B 𝔩
theorem w924106 : w655437 = ∀ g, w143928 (w496424 g) := rfl
theorem w010026 : v286093 = ∀ g, w143928 (w089228 g) := rfl
def w620892 (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, w816164 g M' 𝒯
def w202300 (σ : ℂ ≃+* ℂ) (u : ℕ → v460876 g ℤ) (N : ℕ) (τ τ' : w300491 g) : Prop :=
  ∃ u₁, w180751 σ τ τ' u₁ ∧ w217070 N (u₁ N) (u N)
def w730679 (σ : ℂ ≃+* ℂ) (u : ℕ → v460876 g ℤ) (B X : Set (w300491 g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, w202300 σ u N τ τ'
def v893965 (X : Set (w300491 g)) (x : w300491 g) : Prop := x ∈ X ∧ ∀ γ : w467740 g, v089970 γ.1 x ∈ X → v089970 γ.1 '' X = X

def w145811 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ w499241 g, ∃ τ₁', w202300 σ u N τ₁ τ₁'
def w988198 : Prop := ∀ g, (∀ (τ : w300491 g) (y : w613553 g → ℚ) (m : w613553 g → ℤ), w456816 τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * w456816 τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (w500648 M : Set (w300491 g → ℂ)) ⊆ w500648 M' ∧ w006465 g M' ≤ w006465 g M
def v824674 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → F.v827334 (w499241 g) (w814753 M) 𝒯
def w773193 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → w496424 g M ∧ ∀ (𝔩 : Lie g) τ, w496948 𝔩 τ → ∀ f ∈ w500648 M, ∀ f' ∈ w500648 M,
  (∀ x ∈ v460018 𝔩 τ, f x * f' x = 0) → (∀ x ∈ v460018 𝔩 τ, f x = 0) ∨ ∀ x ∈ v460018 𝔩 τ, f' x = 0
theorem w062083 (h : w089537) (h' : w773193) : w655437 := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def v458626 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u →
  (∃ u', w180751 σ.symm τ' τ u' ∧ ∀ N, 0 < N → w217070 N (u' N * u N) 1 ∧ w217070 N (u N * u' N) 1 ∧
    ∀ x x', w202300 σ u N x x' ↔ w202300 σ.symm u' N x' x) ∧
  ∀ (γ : w467740 g) τ'' u'', w180751 σ (v089970 γ.1 τ) τ'' u'' → ∃ β : w467740 g, τ'' = v089970 β.1 τ' ∧
    ∀ N, 0 < N → w217070 N (u'' N * γ.1) (β.1 * u N)
def v739701 : Prop := ∀ g σ (τ τ' : w300491 g) u (M N : ℕ), w180751 σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.w003027 (w499241 g) (w500648 M) (w202300 σ u N)
def w817818 : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def w171972 : Prop := ∀ g (𝔩 : Lie g) τ (β : w467740 g), v970510 𝔩 τ → v089970 β.1 '' v460018 𝔩 τ = v460018 𝔩 τ → w773707 (v886128 β.1) 𝔩 𝔩 ∧
  (w217070 4 β.1 1 ∨ w217070 4 β.1 (-1) → ∀ z : v460876 g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → v886128 β.1 * z = z * v886128 β.1)
def w223325 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def w534748 : Prop := ∀ g (u : ℕ → v460876 g ℤ), (∀ N N', 0 < N' → N ∣ N' → w217070 N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, w217070 N (u N * v) 1) → ∀ U U' : Submodule ℚ (v460876 g ℚ), v743419 u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ w070701 : Submodule ℚ (v460876 g ℚ), v743419 u U w070701 → v743419 u U (U' ⊓ w070701 : Submodule ℚ (v460876 g ℚ))) ∧
    v743419 u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (v460876 g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (v460876 g ℚ))
def w790561 : Prop := ∀ g M ρ (x' x : w300491 g) u (𝔩 : Lie g) τ₀ (B : Set (w300491 g)), w620892 g M → w180751 ρ x' x u → w496948 𝔩 τ₀ →
  x' ∈ B → w004646 M B → (∀ τ' ∈ B, ∃ τ ∈ w059429 (w006465 g M) (v460018 𝔩 τ₀), w202300 ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ w006465 g M, x ∈ v089970 γ.1 '' v460018 𝔩 τ₀ ∧ w730679 ρ u B (v089970 γ.1 '' v460018 𝔩 τ₀)
def w998768 : Prop := ∀ g M 𝒯 ρ (x' x : w300491 g) u (𝔩 w431854 : Lie g) (B : Set (w300491 g)), w816164 g M 𝒯 → w180751 ρ x' x u →
  v970510 𝔩 x → v893965 (v460018 𝔩 x) x → x' ∈ B → w730679 ρ u B (v460018 𝔩 x) → v970510 w431854 x' → v858877 M B w431854 → v743419 u w431854 𝔩
def w930921 : Prop := ∀ g M ρ (y' y : w300491 g) u₀ (𝔩 : Lie g) τ₀, w620892 g M → w089228 g M → w180751 ρ y' y u₀ → v970510 𝔩 τ₀ →
  ∃ (w431854 : Lie g) (x' x : w300491 g) (u : ℕ → v460876 g ℤ), v970510 w431854 x' ∧ v893965 (v460018 𝔩 τ₀) x ∧ w180751 ρ x' x u ∧ v743419 u w431854 𝔩 ∧
    F.w373349 (flip (w202300 ρ u₀ (2 * M ^ 2))) (w059429 (w006465 g M) (v460018 𝔩 τ₀)) ⊆ w059429 (w006465 g M) (v460018 w431854 x')
def w570065 : Prop := ∀ g M σ (τ τ' : w300491 g) u (𝔩 : Lie g), w620892 g M → w089228 g M → w180751 σ τ τ' u → v970510 𝔩 τ →
  ∃ w431854 : Lie g, v970510 w431854 τ' ∧ Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 ∧ w457948 w431854 τ' = w457948 𝔩 τ ∧
    w730679 σ u (v460018 𝔩 τ) (v460018 w431854 τ')
def w182288 : Prop := ∀ g M σ (τ τ' : w300491 g) u (𝔩 w431854 : Lie g), w620892 g M → w089228 g M → w180751 σ τ τ' u → v970510 𝔩 τ →
  v970510 w431854 τ' → Module.finrank ℚ w431854 = Module.finrank ℚ 𝔩 → w730679 σ u (v460018 𝔩 τ) (v460018 w431854 τ') → v743419 u 𝔩 w431854 ∧
    ∀ τ₁ ∈ v460018 𝔩 τ, ∃ τ₁' ∈ v460018 w431854 τ', ∃ u₁, w180751 σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : w467740 g,
      w217070 4 γ.1 1 ∧ v089970 γ.1 '' v460018 w431854 τ' = v460018 w431854 τ' ∧ w217070 N (u₁ N) (γ.1 * u N)
def w600746 : Prop := ∀ g σ (τ τ' : w300491 g) u, w180751 σ τ τ' u → w296332 τ → w296332 τ'
def w887087 : Prop := w089537 → v286093 → w129794 → w973823 → w814132 → w753698 → w406020 → w467448 → v458626 → w534748 → w570065 → w182288 → w600746 → w573373

end w810138
