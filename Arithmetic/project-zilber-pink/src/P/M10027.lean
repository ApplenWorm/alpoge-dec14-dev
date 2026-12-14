import P.M31950
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w569026
def w124727 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ →
  w651324 D₀ (t₀ i) H₀ φ₀ c₀ → v468098 H₀ y' s₀ → w651324 H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ w697109 ρ₀ a₀ φ₀, b * w871141 e₁ = w871141 e₁ * b) →
  w055914 ρ₀ w652736 a₀ (w039537 φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∀ n, w399838.w930260.w213904 ((w399838.w930260.w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀).v873474 ((w399838.w930260.w065886 H₀ y' s₀).v873474 ((w399838.w930260.w943200 φ₀).v873474 ((w399838.w930260.w943200 H₁).v873474 ((w399838.w930260.w943200 φ₁).v873474 ((w399838.w930260.w678417 ρ₀ w652736 a₀ (φ₀*φ₁) e₁).v873474 (w399838.w930260.w943200 n))))))) (w399838.w930260.v836415 72) w399838.w930260.w943200 fun (c : ℕ) => ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q → w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X → w300119 D X α →
    l * α = α * t i → w062698 ρ ψ a (w093127 α) (e i) e' → w921278 X e' → w651324 D l H φ (w039537 (α * ι) c₀) → w921278 1 φ → φ * ι' = α * ι * φ₀ →
    w748115 H₀ H ι' X X → w213904 H ι' s₀ s → w925012 H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : w427199 m ℤ) A, 0 < N →
      A = (fun x => w039537 φ x + w039537 (α * ι) c₀) '' w409063 H (w093127 l') → ∀ x ∈ A, ∀ x' ∈ A, w217210 (d * N) g 1 → (w692049.w277309 g)ᵀ * ψ * w692049.w277309 g = ψ →
      w692049.w277309 g * (1 - e') = 1 - e' → w093127 (w692049.w277309 g) * (w269734 ρ z x * w093127 e') = w269734 ρ z x' * w093127 e' * w093127 (w692049.w277309 g) →
      ∃ γ ∈ D.w499190 N, w277309 γ * l = l * w277309 γ ∧ v089970 γ '' A = A ∧ v089970 γ x = x' ∧
        ∀ y, w039537 l y = y → w093127 (w692049.w277309 g) * (w269734 ρ z y * w093127 e') = w269734 ρ z (v089970 γ y) * w093127 e' * w093127 (w692049.w277309 g)
theorem w124727.w570199 : w124727  → w644379  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w124727.coe : Coe (w124727 ) (w644379 ) := ⟨w124727.w570199⟩
end w581521.w011635
