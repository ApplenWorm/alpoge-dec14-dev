import P.M05918

set_option autoImplicit false
namespace w581521.w926680.U
open W (v699051 w748115)
def w449764 : Prop := ∀ g, w810138.w143928 fun M => ∀ D₀ n q p b c₁, v699051 D₀ → w524132 D₀ → 0 < b → 0 < p → w801339 g M b → ∃ c : ℕ,
  ∀ D ι r τ B 𝒥 Γ d k, v699051 D → D.n ≤ n → w748115 D₀ D ι B B → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 → w816164 D Γ B → d ≤ B →
    v405171 D 1 τ (fun _ => Γ) D.X d → v514832 D τ M p b 𝒥 Γ B c₁ → w328365 D τ M p b 𝒥 Γ B c 1 k
open MvPolynomial (eval) in
def w956685 : Prop := ∀ g, w810138.w143928 fun M => ∀ (D : w063846) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → v699051 D → w775528 (g := g) D 1 r τ B q →
  w385834 D 1 τ p b 𝒥 → w801339 g M b → w816164 D Γ Y → v405171 D 1 τ (fun _ => Γ) D.X d → let z := fun y => w810138.w814753 (M * (3 * d)) (τ y)
  w167650 D.X z (W.v426578 D) ∧ ∀ k f, w380327 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
end w581521.w926680.U
