import P.M57602

set_option autoImplicit false
noncomputable section
namespace w581521

def w361060 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L → v724242 L J₀ Γ →
    v006856 L J₀ Γ ∧ ∀ V, w989219 L J₀ Γ V → {Q | Maximal (fun S => w733592 L J₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, w733592 L J₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => w733592 L J₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

end w581521
