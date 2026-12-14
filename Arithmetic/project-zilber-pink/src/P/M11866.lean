import P.M76228

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 MvPolynomial

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ)

def w838303 (b : ℕ) (S : Set (Fin n → ℝ)) : Prop :=
  ∃ η : ℂ, (∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 b P ∧ aeval (fun _ => η) P = 0) ∧
    ∃ 𝓔 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔, w117227 b P) ∧
      S = {J ∈ v202846 L J₀ | ∀ P ∈ 𝓔, ∀ x ∈ v439092 L J₀ θ {J}, aeval (fun o => o.elim η x) P = 0}

def v519074 (M : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ Γ : Subgroup (GL (Fin n) ℤ), w499190 L J₀ M ≤ Γ → Γ ≤ w499190 L J₀ 1 → ∀ S, (∀ ω : ℕ, w571007 L J₀ Γ ω S → w838303 L J₀ θ (c ω) S) ∧
    ∀ V W, w061664 L J₀ Γ V W → IsLeast {S | w733592 L J₀ Γ S ∧ W ⊆ S} S → v005280 L J₀ Γ W (V ∩ S)

def v531393 : Prop := v783589 fun {n} L J₀ M s => ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ, v827334 L J₀ θ M (w927159 s) ζ ∧
  v475981 L J₀ θ M ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) ∧ v519074 L J₀ θ M fun ω => w927159 (ω + s)

end w399838
