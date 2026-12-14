import P.M74762

set_option autoImplicit false
noncomputable section
namespace w581521

def v801307 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)) (M : ℕ), J₀ ∈ w715738 L → v724242 L J₀ Γ → 0 < M →
    (∀ γ, w323984 L J₀ γ → (∀ i j, (M : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) →
      ∃ c : w067722 L J₀ Γ, ∀ S, w733592 L J₀ Γ S → dim L J₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.w943908 ∅ d J

end w581521
