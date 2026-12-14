import P.M73067
import P.M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w209888
open Matrix Complex MvPolynomial
open w692049 (w277309 w962158 Eqv)
open W (w039537 w748115 v699051 v200799 w134706 v413262)
open w926680 (v782114 w871141)
open E (w870640 w202300 w290982 w424432)
open w234091 (w591806)
variable (S : w911996)
def w772020 : Prop := ∀ D, v782114 D → w399838.Y.w213904 (w399838.Y.w943200 D) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ y U (B M : ℕ), D.w668408 U y → D.v699124 U B → (∃ a ∈ U, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ U) →
  0 < M → 3 ∣ M → w407988 D (D.w499190 M) U y ((B + M + 2) ^ c)
def w582333 : Prop := ∀ D, v782114 D → w399838.Y.w213904 ((w399838.w814828.w859874 S D).v873474 (w399838.Y.w943200 D)) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c : ℕ) => ∀ y k η V δ (B B' N d : ℕ) i₀ i₁
  (q : Fin (D.w457948 V y + 1) → MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ), (S.C D).w231743 k y → (S.C D).v489348 k y η →
  D.w496948 V y → D.v699124 V B' → D.Hom D δ → w962158 N δ → w407988 D (D.w499190 (3 * N ^ 2)) V y d → B' + N + d ≤ B →
  (∀ i, (q i).totalDegree ≤ B ∧ ∀ μ, |(q i).coeff μ| ≤ B) → let X : ℝ := (Module.finrank ℚ k + η + B + 2) ^ c
  ∃ P : MvPolynomial _ ℂ, P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ X ∧ (∀ μ, w134706 X (P.coeff μ)) ∧ ∀ x ∈ D.v460018 V y,
    (S.C D).θ 3 x i₀ ≠ 0 → (S.C D).θ 3 (w039537 δ x) i₁ ≠ 0 → eval (fun i => aeval (Sum.elim (w810138.F.v343061 ((S.C D).θ 3) i₀ x)
      (w810138.F.v343061 ((S.C D).θ 3) i₁ (w039537 δ x))) (q i)) P = 0
end w581521.w209888
