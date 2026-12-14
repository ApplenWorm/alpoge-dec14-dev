import P.M00909
import P.M17692

set_option autoImplicit false
noncomputable section
namespace v805736
open Matrix Complex v805736.w693728
open w810138 (w300491 v460876 w467740 Lie w529675 v089970 den w408147 v232593 w499241 w040329 toR w814753 w344779 w500648 w006465 w816164 w496948 w668408 v460018 w217070)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def w041377 (δ : w467740 g) : v460876 g ℝ := δ.1.map (Int.cast : ℤ → ℝ)
structure w011028 (X : Set (w300491 g)) (M b : ℕ) (u : w300491 g → ℂ) : Prop where
  w499379 : w750543 X u
  inv : ∀ τ ∈ X, ∀ τ' ∈ X, ∀ s : ℂ, w814753 M τ' = s • w814753 M τ → u τ' = s ^ b * u τ
  bdd : ∃ C : ℝ, ∀ τ ∈ X, ‖u τ‖ ≤ C * ‖w814753 M τ‖ ^ b
structure v568754 (𝔥 : Lie g) {G : Type} [Group G] (a : G → w300491 g → w300491 g) (j : G → w300491 g → ℂ) (w : ℕ) (G₀ : Subgroup G)
    (M : ℕ) (𝒯 : Finset (Finset (w529675 g M))) : Prop where
  w996675 : w194980 𝔥 a j w
  w441847 : w816164 g M 𝒯
  w831843 : G₀.Normal
  fin : G₀.FiniteIndex
  rep : ∀ γ ∈ G₀, ∃ δ, v208099 𝔥 a j w γ δ
  sep : ∀ δ ∈ w006465 g M, ∀ τ ∈ v232593 𝔥, v089970 δ.1 τ ∈ v232593 𝔥 → ∃ γ ∈ G₀, ∀ σ ∈ v232593 𝔥,
    a γ σ = v089970 δ.1 σ ∧ j γ σ ^ 2 = (den δ.1 σ).det ^ (2 * w)

def w550012 : Prop := ∀ g, (∀ (δ : w467740 g) τ, w399316 (w041377 δ) τ = v089970 δ.1 τ ∧ w955545 (w041377 δ) τ = den δ.1 τ) ∧
  (∀ δ : w467740 g, w041377 δ ∈ symplecticGroup (Fin g) ℝ) ∧ (∀ τ : w300491 g, w399316 1 τ = τ) ∧
  ∀ u ∈ symplecticGroup (Fin g) ℝ, w750543 (w499241 g) (fun τ => (w955545 u τ).det) ∧ (∀ p q, w750543 (w499241 g) fun τ => w399316 u τ p q) ∧
    ∀ τ ∈ w499241 g, w399316 u τ ∈ w499241 g ∧ w040329 (w399316 u τ) = u * w040329 τ * u⁻¹ ∧
      ‖(w955545 u τ).det‖ ^ 2 * ((w399316 u τ).map im).det = (τ.map im).det ∧ ∀ v ∈ symplecticGroup (Fin g) ℝ,
        w399316 (v * u) τ = w399316 v (w399316 u τ) ∧ w955545 (v * u) τ = w955545 v (w399316 u τ) * w955545 u τ
def w351696 : Prop := ∀ g (𝔥 : Lie g) τ₀, w668408 𝔥 τ₀ → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ δ : w467740 g, w217070 M₀ δ.1 1 →
  ∀ τ ∈ v232593 𝔥, v089970 δ.1 τ ∈ v232593 𝔥 → w536022 𝔥 (w041377 δ)
def w437506 : Prop := ∀ g (𝔥 : Lie g) τ₀, w668408 𝔥 τ₀ → ∀ u ∈ symplecticGroup (Fin g) ℝ, w536022 𝔥 u → ∃ N : ℕ, 0 < N ∧
  ∀ δ : w467740 g, w217070 N δ.1 1 → w536022 𝔥 (w041377 δ) → ∃ δ' : w467740 g, u * w041377 δ = w041377 δ' * u
def w739289 : Prop := w550012 → w437506 → w402773
def w199456 : Prop := ∀ g M 𝒯, w816164 g M 𝒯 → ∀ (𝔩 : Lie g) τ₀, w496948 𝔩 τ₀ → ∀ b u, w011028 (v460018 𝔩 τ₀) M b u →
  v556251 (v460018 𝔩 τ₀) (w500648 M) {τ ∈ v460018 𝔩 τ₀ | u τ = 0}
def w190024 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w G₀ M 𝒯, v568754 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ w382262 𝔥 a j w G₀, ∀ T ∈ 𝒯, ∃ e b : ℕ, 0 < e ∧ w011028 (v232593 𝔥) M b fun τ => w344779 M T τ * f τ ^ e
def w182246 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w G₀ M 𝒯, v568754 𝔥 a j w G₀ M 𝒯 →
  ∃ Λ : Subgroup G, Λ.FiniteIndex ∧ (∀ γ ∈ Λ, ∃ δ ∈ w006465 g M, ∀ τ ∈ v232593 𝔥, a γ τ = v089970 δ.1 τ) ∧
    ∀ h ∈ w500648 M, ∃ f ∈ w382262 𝔥 a j w Λ, ∀ τ ∈ v232593 𝔥, f τ = 0 ↔ h τ = 0
def w876214 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w, w194980 𝔥 a j w →
  ∀ (Λ : Subgroup G), ∀ f ∈ w382262 𝔥 a j w Λ,
    (Λ.Normal → ∀ γ, ∃ f' ∈ w382262 𝔥 a j w Λ, ∀ τ ∈ v232593 𝔥, f' τ = 0 ↔ f (a γ τ) = 0) ∧
    (Λ.FiniteIndex → ∀ Γ, ∃ f' ∈ w382262 𝔥 a j w Γ, ∀ τ ∈ v232593 𝔥, f' τ = 0 ↔ ∃ γ ∈ Γ, f (a γ τ) = 0)
def w473844 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w G₀ M 𝒯, v568754 𝔥 a j w G₀ M 𝒯 →
  ∀ Γ, G₀ ≤ Γ → ∀ W, v556251 (v232593 𝔥) (w382262 𝔥 a j w Γ) W ↔ v556251 (v232593 𝔥) (w500648 M) W ∧ v609327 a Γ W = W
def w372179 : Prop := w199456 → w190024 → w182246 → w876214 → w473844
def w390190 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w, w194980 𝔥 a j w →
  ∀ γ, ∀ 𝔨 ≤ 𝔥, ∃ w395336 ≤ 𝔥, a γ '' v232593 𝔨 = v232593 w395336
def w411425 : Prop := ∀ (A : Type) (X S D : Set A) (𝓕 : Set (A → ℂ)) (w060384 : Set A → Prop), w810138.F.w937705 X 𝓕 →
  w810138.F.w755641 X 𝓕 w060384 → w060384 S → D ⊆ S → (∀ Z Z', v556251 X 𝓕 Z → v556251 X 𝓕 Z' → Z ⊆ S → Z ∩ D ⊆ Z' → Z ⊆ Z') →
  w810138.F.w937705 D 𝓕 ∧ (∀ W, w989219 X 𝓕 W → W ⊆ S → w989219 D 𝓕 (W ∩ D)) ∧ v043199 D 𝓕 D = v043199 X 𝓕 S ∧
    w810138.F.w755641 D 𝓕 (fun Y => ∃ T, w060384 T ∧ T ⊆ S ∧ Y = T ∩ D) ∧
    (w485932 X 𝓕 w060384 → w485932 D 𝓕 fun Y => ∃ T, w060384 T ∧ T ⊆ S ∧ Y = T ∩ D)
def w675701 : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → w300491 g → w300491 g) j w G₀ M 𝒯, v568754 𝔥 a j w G₀ M 𝒯 →
  ∀ f ∈ w382262 𝔥 a j w ⊤, ∀ τ₀ ∈ v232593 𝔥, f τ₀ ≠ 0 → ∃ k f', w232148 𝔥 a j w ⊤ k f' ∧ f' τ₀ ≠ 0 ∧
    (∀ τ ∈ v232593 𝔥, f τ = 0 → f' τ = 0) ∧ ∃ C : ℝ, ∀ τ ∈ v232593 𝔥, ‖f' τ‖ ^ 2 * (τ.map im).det ^ (w * k) ≤ C
def w424917 : Prop := w351696 → w182246 → w876214 → w473844 → w390190 → w411425 → v690086

example {A : Type} (X : Set A) 𝓕 w060384 : w485932 X 𝓕 w060384 = w810138.F.w485932 X 𝓕 w060384 ∧
  w912452 X 𝓕 w060384 = w810138.F.w912452 X 𝓕 w060384 := ⟨rfl, rfl⟩

end v805736
