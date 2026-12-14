import P.M11866

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ)

structure v748001 (Γ : Subgroup (GL (Fin n) ℤ)) {r' : ℕ} (Θ : Fin r' → w196953 L J₀ → ℂ) (K : Set ℂ) (s : ℕ) : Prop where
  form : ∃ k ≤ s, ∀ i, w232148 L J₀ Γ k (Θ i)
  sep : ∀ J ∈ v202846 L J₀, ∀ J' ∈ v202846 L J₀, v439092 L J₀ Θ {J} = v439092 L J₀ Θ {J'} → ∃ γ ∈ Γ, J' = v089970 γ J
  rat : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ J ∈ v202846 L J₀, ∃ J' ∈ v202846 L J₀,
    (σ ∘ ·) '' v439092 L J₀ θ {J} = v439092 L J₀ θ {J'} ∧ (σ ∘ ·) '' v439092 L J₀ Θ {J} = v439092 L J₀ Θ {J'}

def w222283 (M s : ℕ) (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ Γ, v185394 L J₀ Γ s → ∀ V, v556251 L J₀ Γ V → ∀ (r' : ℕ) (Θ : Fin r' → w196953 L J₀ → ℂ) (δ D e : ℕ) (K : IntermediateField ℚ ℂ),
    0 < e → v715206 D K → ζ ∈ K → v748001 L J₀ θ (Γ ⊓ w499190 L J₀ M) Θ K s → w651722 L J₀ Θ K δ V →
      w133511 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def w073293 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ, v724242 L J₀ Γ → ∀ S, let Z := {J | ∃ γ ∈ w499190 L J₀ M, ∃ J' ∈ S, J = v089970 γ J'}
    (∀ ω : ℕ, w571007 L J₀ Γ ω S → w838303 L J₀ θ (c ω) Z) ∧
      ∀ V W, w061664 L J₀ Γ V W → IsLeast {S | w733592 L J₀ Γ S ∧ W ⊆ S} S → v005280 L J₀ Γ W (V ∩ Z)

def w057328 : Prop := v783589 fun {n} L J₀ M s => ∀ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ) ζ, v827334 L J₀ θ M s ζ →
  w222283 L J₀ θ M s ζ (w131897 n (w927159 s)) (w927159 s) ∧ w073293 L J₀ θ M fun ω => w927159 (ω + s)

def v665085 : Prop := v783589 fun L J₀ M s => ∀ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ) ζ, v827334 L J₀ θ M s ζ →
  ∀ Γ, v724242 L J₀ Γ → ∀ V, v556251 L J₀ Γ V → ∃ (s' r' : ℕ) (Θ : Fin r' → w196953 L J₀ → ℂ) (δ D : ℕ) (K : IntermediateField ℚ ℂ),
    v715206 D K ∧ ζ ∈ K ∧ v748001 L J₀ θ (Γ ⊓ w499190 L J₀ M) Θ K s' ∧ w651722 L J₀ Θ K δ V

end w399838
