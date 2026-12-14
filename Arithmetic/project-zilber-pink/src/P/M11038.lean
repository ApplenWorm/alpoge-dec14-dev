import P.M76228

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def w069454 (C : ℕ) (𝒲 : Set (Set (Fin n → ℝ))) : Prop :=
  𝒲.Finite ∧ 𝒲.ncard ≤ C ∧ ∀ W ∈ 𝒲, ∃ Z, v468098 L J₀ Γ C Z ∧ v005280 L J₀ Γ W Z

def w931638 (C : ℕ → ℕ) : Prop := ∀ δ V, v468098 L J₀ Γ δ V →
  w069454 L J₀ Γ (C δ) {Q | Maximal (fun S => w733592 L J₀ Γ S ∧ S ⊆ V) Q} ∧
  ∀ S, w989219 L J₀ Γ V → IsLeast {S | w733592 L J₀ Γ S ∧ V ⊆ S} S →
    (∃ 𝒲, w069454 L J₀ Γ (C δ) 𝒲 ∧ (∀ W ∈ 𝒲, W ⊂ V) ∧ ∀ T, w733592 L J₀ Γ T →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ ⋃₀ 𝒲) ∧
    (dim L J₀ Γ V = 1 → ∃ F : Finset (Fin n → ℝ), F.card ≤ C δ ∧ ∀ T, w733592 L J₀ Γ T →
      dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S → ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, v089970 γ J ∈ F)

def w624524 : Prop := ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (s : ℕ),
  J₀ ∈ w715738 L → v721114 L s → v185394 L J₀ Γ s → w931638 L J₀ Γ fun δ => ack 22 (δ + s + 1)

end w399838
