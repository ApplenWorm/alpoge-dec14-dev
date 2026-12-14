import P.M05918
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680
open Matrix Complex
open W hiding v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w810138 (w300491 v460876 w613553 w499241 w040329 w814753 w805591 toR v886128 w238469 w143928)
open MvPolynomial
section
variable {g : ℕ}
variable (D : w063846) (l : w427199 D.n ℚ) (r : Fin D.n → v460876 g ℚ) (τ : w295602 D.n ℝ → w300491 g)
end
def w938699 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → ℚ → ∀ (D : w063846) {g : ℕ}, w427199 D.n ℚ → (Fin D.n → v460876 g ℚ) → (w295602 D.n ℝ → w300491 g) → ℕ → Prop) : Prop :=
  ∀ n g q, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 ((w399838.w930260.w943200 q).v873474 (Sₜ)))) w185926 w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) l r τ B, D.n ≤ n → v699051 D → |(w825663 D.L ℤ).det| ≤ (B : ℕ) → w775528 (g := g) D l r τ B q → P c q D l r τ B
def w179089 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 8) (w399838.w930260.w943200 g) fun M => (w399838.w930260.w213904 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 M)) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun b => b > 0 ∧ w801339 g M b) ∧ ∀ δ : w810138.w467740 g, w810138.w217070 (2 * M ^ 2) δ.1 1 → δ ∈ w810138.w006465 g M
theorem w179089.w570199 : w179089  → w224452  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w179089.coe : Coe (w179089 ) (w224452 ) := ⟨w179089.w570199⟩
def w860323 : Prop := ∀ m, w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c : ℕ) => ∀ (ψ e : w427199 m ℚ) g B, ψᵀ = -ψ → ψ.det ≠ 0 → w921278 B ψ → w921278 B ψ⁻¹ → w921278 B e → e * e = e →
  eᵀ * ψ = ψ * e → e.rank = 2 * g → ∃ (σ : Matrix (w613553 g) (Fin m) ℚ) (σ' : Matrix (Fin m) (w613553 g) ℚ), σ * σ' = 1 ∧ σ' * σ = e ∧
    σ'ᵀ * ψ * σ' = J (Fin g) ℚ ∧ w806956 ((B + 2) ^ c) σ ∧ w806956 ((B + 2) ^ c) σ'
theorem w860323.w570199 : w860323  → w190434  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w860323.coe : Coe (w860323 ) (w190434 ) := ⟨w860323.w570199⟩
def w239772 : Prop := ∀ m, w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (c : ℕ) => ∀ (Q A : w427199 m ℝ) (U : Set (w427199 m ℤ)) (B : ℕ), Q.PosDef → A ^ 3 = -A →
  A ∈ Submodule.span ℝ (w810138.w163463 '' U) → (∀ u ∈ U, (∀ i j, |u i j| ≤ B) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧
    (w810138.w163463 u)ᵀ * Q = -(Q * w810138.w163463 u)) → ∃ d : ℕ, 0 < d ∧ d ≤ (B + 2) ^ c ∧ ∀ i j, w134706 (c * Real.log (B + 2)) (d * (I * A i j)) ∧
      ∀ σ : ℂ ≃+* ℂ, (σ (I * A i j)).re = 0
theorem w239772.w570199 : w239772  → w194740  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w239772.coe : Coe (w239772 ) (w194740 ) := ⟨w239772.w570199⟩
def w910945 : Prop := w938699 (w185926 := (w399838.w930260.v836415 24)) (Sₜ := w399838.w930260.w632472.top) fun c _ D g l r τ B => (∀ i j, ∃ f, D.w750543 f ∧ ∀ y ∈ w409063 D (w093127 l), τ y i j = f y) ∧
  Set.InjOn τ (w409063 D (w093127 l)) ∧ ∀ y ∈ w409063 D (w093127 l), (∀ x ∈ w409063 D (w093127 l), ∃ Λ : w300491 g, Λ.det ≠ 0 ∧
    w805591 (τ x) * (1 + ∑ k, D.co y x k • w871141 (r k)) = Λ * w805591 (τ y)) ∧ ∀ Z, w739545 D Z y → (∃ δ : w810138.w467740 g, ∀ i j,
      |w040329 (w810138.v089970 δ.1 (τ y)) i j| ≤ (B + Z + 2) ^ c) ∧ (w467740 D Z y → ∃ U : Set (v460876 g ℤ), w040329 (τ y) ∈ Submodule.span ℝ (w810138.w163463 '' U) ∧
        ∀ A ∈ U, w238469 A ∧ w576462 A ≤ (B + Z + 2) ^ c ∧ ∀ A' ∈ U, A * A' = A' * A)
theorem w910945.w570199 : w910945  → w381774  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w910945.coe : Coe (w910945 ) (w381774 ) := ⟨w910945.w570199⟩
def w676207 : Prop := w399838.w930260.w883958 → w386569 → w349292 → w017897 → w910945
def w684557 : Prop := ∀ n g q, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 q))) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (p : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 g).v873474 (w399838.w930260.w943200 q))) (w399838.w930260.v836415 8) w399838.w930260.w943200 fun (b : ℕ) => 0 < p ∧ 0 < b ∧ ∀ (D : w063846) l r τ B, D.n ≤ n → v699051 D → w775528 (g := g) D l r τ B q →
  ∃ 𝒥, D.w750543 𝒥 ∧ ∀ y ∈ w409063 D (w093127 l), ‖𝒥 y‖ ^ 2 * v376252 D y ^ p = ((τ y).map im).det ^ b
theorem w684557.w570199 : w684557  → w193751  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w684557.coe : Coe (w684557 ) (w193751 ) := ⟨w684557.w570199⟩
def w705102 : Prop := w938699 (w185926 := (w399838.w930260.v836415 40)) (Sₜ := w399838.w930260.w632472.top) fun c _ D g l _ τ B => l = 1 → ∀ N : ℕ, 0 < N → ∃ Γ, w816164 D Γ ((B + N + 2) ^ c) ∧ ∀ γ ∈ Γ, ∃ δ : w810138.w467740 g,
  w810138.w217070 N δ.1 1 ∧ ∀ y ∈ D.X, τ (v089970 γ y) = w810138.v089970 δ.1 (τ y)
theorem w705102.w570199 : w705102  → w662510  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w705102.coe : Coe (w705102 ) (w662510 ) := ⟨w705102.w570199⟩
def w859029 : Prop := ∀ g, w399838.w930260.w143928 (w399838.w930260.v836415 48) (w399838.w930260.w943200 g) fun M => ∀ (D : w063846) r τ B q p b 𝒥, v699051 D → w775528 (g := g) D 1 r τ B q → w385834 D 1 τ p b 𝒥 →
  (∀ N : ℕ, 0 < N → ∀ P : MvPolynomial _ ℂ, P.IsHomogeneous (2 * b) → (fun y => 𝒥 y * eval (w814753 (M * N) (τ y)) P) ∈ D.w414667) ∧
    ∀ Γ Y k f, w816164 D Γ Y → w380327 D Γ 1 (p * k) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖w514042 D τ M b 𝒥 y‖ ^ k
theorem w859029.w570199 : w859029  → w675701  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w859029.coe : Coe (w859029 ) (w675701 ) := ⟨w859029.w570199⟩
section
variable {g : ℕ} (D : w063846) (τ : w295602 D.n ℝ → w300491 g) (M p b : ℕ) (𝒥 : w295602 D.n ℝ → ℂ) (Γ : Subgroup (w473129 D.n)) (B c : ℕ)
end
end w581521.w926680
