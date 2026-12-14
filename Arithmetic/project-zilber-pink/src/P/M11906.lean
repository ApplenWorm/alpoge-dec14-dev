import P.M99124

set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix
variable {p : ℕ} [Fact p.Prime] (v : w933418.v921748 p) {D : w063846} (C : D.v410370) (s : w933418.v088177) {l : ℕ} (H : w692049.w555103 s.N l)
  (𝒜 : ∀ M, Set (w933418.w289150 v C s M)) (Φ : ∀ {M} (a : w933418.w289150 v C s M), (a.R →+* a.R) → w427199 s.N a.R)
def w316979 : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ φ (x : a.R →+* v.V), w933418.Lift a φ →
  ∃ g ∈ w476069.G H ⊤ (⊤ : Subring ℂ), (Φ a φ).map (fun f => (x f : ℂ)) = (p : ℂ) • g
def w421579 : Prop := ∀ (σ : ℂ ≃+* ℂ) (σ' : v.V →+* v.V), v.w612089 σ ∨ v.w521768 σ → (∀ x, (σ' x : ℂ) = σ x) → ∀ a ∈ 𝒜 3, ∀ b ∈ 𝒜 3,
  ∀ d α β x x₁ y y' u u₁ E E₁ E' E₁' (k : w427199 s.N ℂ), w933418.w940399 D D d α → a.w662836 x y E → b.w662836 x₁ (w933418.v159054 α y) E₁ → C.w180751 σ y y' u →
    C.w180751 σ (w933418.v159054 α y) (w933418.v159054 β y') u₁ → w502244 u u₁ α β → a.w662836 (σ'.comp x) y' E' → b.w662836 (σ'.comp x₁) (w933418.v159054 β y') E₁' →
    E₁ * w933418.v083616 α = k * E → E₁' * w933418.v083616 β = k.map σ * E'
def w149144 (D : w063846) (p : ℕ) : Prop := ∀ d α, w933418.w940399 D D d α → ∃ d' α' j β, Nat.Coprime d' p ∧ w933418.w940399 D D d' α' ∧
  w933418.w940399 D D (p ^ j) β ∧ w933418.Eqv p 3 β 1 ∧ α = α' * β
end w581521.w380013
