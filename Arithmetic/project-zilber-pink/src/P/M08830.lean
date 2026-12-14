import P.M26472

set_option autoImplicit false
noncomputable section
namespace w837530.Q
open Matrix w581521 w175273 MvPolynomial

def w117227 {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def w851393 (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ w117227 R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : w194980 n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def v439092 (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure v827334 (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ w175273.v202846 D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → w175273.w196953 D μ₀ → ℂ),
    (∀ i, w384056 R (χ i) ∧ w175273.w232148 D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, w175273.w012146 D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ v439092 θ (w175273.v202846 D μ₀)
  sep : ∀ μ ∈ w175273.v202846 D μ₀, ∀ μ' ∈ w175273.v202846 D μ₀, v439092 θ {μ} = v439092 θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, w228282.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ w175273.v202846 D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ v439092 θ {μ}, eval x P = 0}
  eqn : ∃ ζ, w851393 R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, w117227 R P) ∧ v439092 θ (w175273.v202846 D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def w838303 (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, w851393 b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, w117227 b P) ∧
    S = {μ ∈ w175273.v202846 D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ v439092 θ {μ}, aeval (fun o => o.elim η x) P = 0}

def v519074 (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | w384056 ω x} →
    w838303 D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ w175273.v232593 D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def w545457 (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → w175273.v724242 D μ₀ Γ → ∀ V b, w228282.v556251 (w175273.v202846 D μ₀) (w175273.w382262 D μ₀ Γ) V →
  w838303 D μ₀ θ b V → {W | w348806 D μ₀ Γ V W}.Finite ∧ {W | w348806 D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, w348806 D μ₀ Γ V W → w838303 D μ₀ θ (c b) W

def w927159 (s : ℕ) : ℕ := ack 26 (s + 1)

def w075803 : Prop := ∀ (n : ℕ) (D : w194980 n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ w175273.w715738 D → v721114 D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), v185394 D μ₀ Λ (w927159 s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ v827334 D μ₀ Λ θ (w927159 s) ∧
      v519074 D μ₀ Λ θ (fun ω => w927159 (ω + s)) ∧ w545457 D μ₀ Λ θ fun b => w927159 (b + s)

end w837530.Q
