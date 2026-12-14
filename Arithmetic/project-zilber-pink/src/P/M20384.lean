import P.M74762

set_option autoImplicit false
noncomputable section
namespace w581521

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def w410865 : Prop :=
  ∀ (c : w067722 L J₀ Γ) s d, ∀ P ∈ v202846 L J₀, ∃ F : Set (Fin n → ℝ), F.Finite ∧
    ∀ J ∈ w832418 L L P, c.w943908 s d J → ∃ γ ∈ Γ, v089970 γ J ∈ F

def w241929 : Prop :=
  ∀ δ, ∃ C : ℕ, ∀ V, w350593 L J₀ Γ δ V → {Q | Maximal (fun S => w733592 L J₀ Γ S ∧ S ⊆ V) Q}.encard ≤ C ∧
    ∀ S, w989219 L J₀ Γ V → dim L J₀ Γ V = 1 → IsLeast {S | w733592 L J₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Fin n → ℝ), F.encard ≤ C ∧ ∀ T, w733592 L J₀ Γ T → dim L J₀ Γ T + 2 ≤ dim L J₀ Γ S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, v089970 γ J ∈ F

def w902875 : Prop :=
  ∀ (m : ℕ) (L' : w148367 m), ∀ P ∈ w715738 L', ∀ V S, w989219 L J₀ Γ V → IsLeast {S | w634093 L J₀ Γ S ∧ V ⊆ S} S →
    ∃ W, v556251 L J₀ Γ W ∧ ¬ V ⊆ W ∧ ∀ T, w634093 L J₀ Γ T → (T ∩ w832418 L L' P).Nonempty →
      dim L J₀ Γ V + dim L J₀ Γ T < dim L J₀ Γ S → V ∩ T ⊆ W

def v949511 : Prop :=
  ∀ (n : ℕ) (L : w148367 n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ w715738 L → v724242 L J₀ Γ →
    w410865 L J₀ Γ ∧ w241929 L J₀ Γ ∧ w902875 L J₀ Γ

end w581521
