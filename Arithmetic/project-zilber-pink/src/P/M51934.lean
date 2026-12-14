import P.M48400
import P.M89270
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
namespace w581521.w926680.U
open W (v699051 w748115)
open MvPolynomial (eval) in
def w381029 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 56) (w399838.w930260.w943200 g) fun M => ∀ (D : w063846) r τ B q p b 𝒥 Γ Y d, 0 < b → 0 < p → v699051 D → w775528 (g := g) D 1 r τ B q →
  w385834 D 1 τ p b 𝒥 → w801339 g M b → w816164 D Γ Y → v405171 D 1 τ (fun _ => Γ) D.X d → let z := fun y => w810138.w814753 (M * (3 * d)) (τ y)
  w167650 D.X z (W.v426578 D) ∧ ∀ k f, w380327 D Γ 1 (p * k) f → W.Int D.X Set.univ (2 * b * k) (fun y => f y / 𝒥 y ^ k) z ∧
    ∃ (i : ℕ) (P Q : MvPolynomial _ ℂ), P.IsHomogeneous (i + 2 * b * k) ∧ Q.IsHomogeneous i ∧ (∃ y ∈ D.X, eval (z y) Q ≠ 0) ∧
      ∀ y ∈ D.X, f y / 𝒥 y ^ k * eval (z y) Q = eval (z y) P
theorem w381029.w570199 : w381029  → w956685  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w381029.coe : Coe (w381029 ) (w956685 ) := ⟨w381029.w570199⟩
end w581521.w926680.U
