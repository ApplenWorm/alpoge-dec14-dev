import P.M86938
import P.M89270
import P.M36881
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w569026
open Matrix Complex
open W hiding w625077 v782114 w356848 w076074 w926431 w158966 w024916 w925012 w867876 w644116 w873392 w999565 w303248 w366903 w727806 w200049 w250165 w822722 w025473
open w964983 (w488775 v930430 w379299 v376252 w595371)
open w926680 hiding w260610 w635875 w867876 w873392 w424917 w075978
open w810138 (w300491 v460876)
section
variable {D : w063846} {m : ℕ} (ρ : Fin D.n → w427199 m ℚ) (ψ a : w427199 m ℚ) (z : w427199 m ℝ)
end
def w004225 (w185926 : ℕ) (Sₜ : w399838.w930260.w632472) (P : ℕ → ∀ (D : w063846) {m : ℕ}, (Fin D.n → w427199 m ℚ) → w427199 m ℚ → w427199 m ℚ → w427199 m ℝ → w295602 D.n ℝ → (Fin 2 → w427199 D.n ℚ) →
    (Fin 2 → w427199 m ℚ) → ℕ → ℚ → Prop) : Prop := ∀ n m, w399838.w930260.w213904 ((w399838.w930260.w943200 n).v873474 ((w399838.w930260.w943200 m).v873474 (Sₜ))) w185926 w399838.w930260.w943200 fun (c : ℕ) => ∀ (D : w063846) ρ ψ a z y t e X q, D.n ≤ n →
  w765278 (m := m) ρ ψ a z y t e X q → P c D ρ ψ a z y t e X q
def w135086 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ → v010796 ρ₀ w652736 z₀ y₀ → ∀ n, w399838.w930260.w213904 ((w399838.w930260.w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 24) w399838.w930260.w943200 fun (c : ℕ) => w399838.w930260.w213904 ((w399838.w930260.w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀).v873474 (w399838.w930260.w943200 n)) (w399838.w930260.v836415 24) w399838.w930260.w943200 fun (q : ℚ) =>
  ∀ D ι X t, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → w213904 D ι t₀ t → ∃ m ρ ψ a z e, w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e ((X + 2) ^ c) q ∧
    w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e ((X + 2) ^ c)
theorem w135086.w570199 : w135086  → w506671  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w135086.coe : Coe (w135086 ) (w506671 ) := ⟨w135086.w570199⟩
def w519305 : Prop := w004225 (w185926 := (w399838.w930260.v836415 48)) (Sₜ := w399838.w930260.w632472.top) fun c D m ρ ψ a z _ t e X _ => (∀ h ∈ w997872 D, ∃ A, Lift ρ ψ a h A) ∧ (∀ y ∈ D.X, v010796 ρ ψ z y) ∧
  (∀ B α i, w300119 D B α → ∃ e', w062698 ρ ψ a (w093127 α) (e i) e' ∧ w921278 ((X + B + 2) ^ c) e' ∧ ∀ γ ∈ D.w499190 3,
    w277309 γ * α * t i * α⁻¹ = α * t i * α⁻¹ * w277309 γ → w062698 ρ ψ a (w093127 (w277309 γ * α)) (e i) e') ∧
  ∀ γ ∈ D.w499190 3, ∃ A : w427199 m ℤ, A.det ≠ 0 ∧ (ψ⁻¹ * (w692049.w277309 A)ᵀ * ψ * w692049.w277309 A).trace ≤ (X + 2) ^ c ∧ w692049.w277309 A * a = a * w692049.w277309 A ∧
    ∀ x, w093127 (w692049.w277309 A) * v647467 ρ x = v647467 ρ (v089970 γ x) * w093127 (w692049.w277309 A)
theorem w519305.w570199 : w519305  → w496632  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w519305.coe : Coe (w519305 ) (w496632 ) := ⟨w519305.w570199⟩
def w609288 : Prop := v508713 → w386569 → w349292 → w017897 → w325972 → w260610 → w519305
def w334225 : Prop := ∀ D₀ m₀ ρ₀ w652736 a₀ z₀ y₀ t₀ e₀, w704127 (D := D₀) (m := m₀) ρ₀ w652736 a₀ y₀ z₀ t₀ e₀ → w399838.w930260.w213904 (w399838.w930260.w873665 ρ₀ w652736 a₀ y₀ z₀ t₀ e₀) (w399838.w930260.v836415 8) w399838.w930260.w856118 fun η => η > 0 ∧ ∀ D ι X t m ρ ψ a z e q,
  w748115 D₀ D ι X X → w213904 D ι t₀ t → w765278 (m := m) ρ ψ a z (w039537 ι y₀) t e X q → w528174 ρ ψ a z ι ρ₀ w652736 a₀ z₀ e₀ e X →
  ∀ B T (α l : Fin 2 → _) (e' : Fin 2 → _) x, (∀ i, w300119 D B (α i) ∧ l i * α i = α i * t i ∧ w062698 ρ ψ a (w093127 (α i)) (e i) (e' i)) →
    w783655 D (w039537 ι y₀) t η T l x → (e' 0).rank ≤ (e' 1 * e' 0).rank + (minpoly ℚ a).natDegree
theorem w334225.w570199 : w334225  → w001044  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w334225.coe : Coe (w334225 ) (w001044 ) := ⟨w334225.w570199⟩
def w203041 : Prop := ∀ m, w399838.w930260.w213904 (w399838.w930260.w943200 m) (w399838.w930260.v836415 16) w399838.w930260.w943200 fun (c : ℕ) => ∀ (ψ a : w427199 m ℚ) (X : ℕ) (u : Fin 2 → w427199 m ℝ), ψᵀ = -ψ → ψ.det ≠ 0 → aᵀ * ψ + ψ * a = 0 →
  Irreducible (minpoly ℚ a) → w921278 X ψ → w921278 X ψ⁻¹ → w921278 1 a → -(a * a).trace ≤ X →
  (∀ i, u i ∈ Algebra.adjoin ℝ {w093127 a} ∧ u i ^ 2 = -1) → (∃ Q : w427199 m ℝ, Q.PosDef ∧ (w093127 a)ᵀ * Q = -(Q * w093127 a)) →
  ∃ g ≤ m, ∃ (τ : Fin 2 → w300491 g) (Z : Fin 2 → Set (v460876 g ℤ)), (∀ i, τ i ∈ w810138.w499241 g ∧
    w810138.w040329 (τ i) ∈ Submodule.span ℝ (w810138.w163463 '' Z i) ∧ ∀ A ∈ Z i, w576462 A ≤ (X + 2) ^ c ∧ w810138.w238469 A ∧ ∀ A' ∈ Z i, A * A' = A' * A) ∧
    ∀ (Q j : w427199 m ℝ) (e : Fin 2 → w427199 m ℚ) (B : ℕ), Q.PosDef → j * w093127 a = w093127 a * j → jᵀ * w093127 ψ + w093127 ψ * j = 0 →
      (∀ i, e i * e i = e i ∧ (e i)ᵀ * ψ = ψ * e i ∧ a * e i = e i * a ∧ w921278 B (e i) ∧ j * w093127 (e i) = w093127 (e i) * j ∧
        j ^ 2 * w093127 (e i) = -w093127 (e i) ∧ Q * w093127 (e i) = w093127 ψ * j * w093127 (e i)) → (e 0).rank = (e 1).rank →
      (e 0).rank ≤ (e 1 * e 0).rank + (minpoly ℚ a).natDegree → w568236 a u j e →
      ∃ φ φ' : Matrix (Fin m ⊕ w810138.w613553 g) (Fin m ⊕ w810138.w613553 g) ℚ, w806956 ((X + B + 2) ^ c) φ ∧ φ' * φ = fromBlocks (e 0) 0 0 1 ∧
        φ = fromBlocks (e 1) 0 0 1 * φ * fromBlocks (e 0) 0 0 1 ∧ φ.map Rat.cast * fromBlocks j 0 0 (w810138.w040329 (τ 0)) =
          fromBlocks j 0 0 (w810138.w040329 (τ 1)) * φ.map Rat.cast ∧ ((fromBlocks ψ 0 0 (-J (Fin g) ℚ))⁻¹ * φᵀ *
            fromBlocks ψ 0 0 (-J (Fin g) ℚ) * φ).trace ≤ (X + B + 2) ^ c
theorem w203041.w570199 : w203041  → w769723  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine w399838.w930260.w213904.w354858 fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance w203041.coe : Coe (w203041 ) (w769723 ) := ⟨w203041.w570199⟩
end w581521.w569026
