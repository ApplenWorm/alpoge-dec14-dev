import P.M23661

set_option autoImplicit false
noncomputable section
namespace w399838
open w581521 MvPolynomial

variable {n : ℕ} (L : w148367 n) (J₀ : Fin n → ℝ) {r : ℕ} (θ : Fin r → w196953 L J₀ → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

structure w620157 (R : ℕ) (ζ : ℂ) : Prop where
  card : r ≤ R
  form : ∃ k, 0 < k ∧ k ≤ R ∧ (∀ i, w232148 L J₀ Γ k (θ i)) ∧
    ∀ j f, w232148 L J₀ Γ (k * j) f → ∀ x ∈ v439092 L J₀ θ (v202846 L J₀), ∃ (e : ℕ) (P Q : MvPolynomial (Fin r) ℂ),
      P.IsHomogeneous (e + j) ∧ Q.IsHomogeneous e ∧ eval x Q ≠ 0 ∧
        ∀ J B, w012146 L J₀ J B → f B * eval (θ · B) Q = eval (θ · B) P
  ne : 0 ∉ v439092 L J₀ θ (v202846 L J₀)
  sep : ∀ J ∈ v202846 L J₀, ∀ J' ∈ v202846 L J₀, v439092 L J₀ θ {J} = v439092 L J₀ θ {J'} → ∃ γ ∈ Γ, J' = v089970 γ J
  alg : ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 R P ∧ aeval (fun _ => ζ) P = 0
  eqn : ∃ 𝓔 𝓧 : Set (MvPolynomial (Option (Fin r)) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, w117227 R P) ∧ v439092 L J₀ θ (v202846 L J₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def w205981 (ζ : ℂ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop :=
  ∀ V, v556251 L J₀ Γ V →
    (∃ (δ D : ℕ) (K : IntermediateField ℚ ℂ), v715206 D K ∧ ζ ∈ K ∧ w651722 L J₀ θ K δ V) ∧
    ∀ (δ D e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → v715206 D K → ζ ∈ K → w651722 L J₀ θ K δ V →
      w133511 L J₀ Γ θ K (C δ e * (D : ℝ) ^ (1 / (e : ℝ))) ((C δ 1 * D : ℝ) ^ κ) V

def w420992 : Prop := v783589 fun {n} L J₀ M s => ∀ Γ, v185394 L J₀ Γ s → ∃ (r : ℕ) (θ : Fin r → w196953 L J₀ → ℂ), ∃ ζ,
  w620157 L J₀ θ (Γ ⊓ w499190 L J₀ M) (w927159 s) ζ ∧ w205981 L J₀ θ Γ ζ (w131897 n (w927159 (w927159 s))) (w927159 (w927159 s)) ∧
    w073293 L J₀ θ M fun ω => w927159 (ω + w927159 s)

end w399838
