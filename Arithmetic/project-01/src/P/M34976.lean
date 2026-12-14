import P.M58304
import P.M00384
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w571978 : Prop := ∀ g, ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → ∃ C : ℝ, C ≤ w299695.E 1 R₀ ∧
  1 ≤ C ∧ ∀ τ ∈ w499241 g, (∀ (γ : w467740 g) x, v156560 (v089970 γ.1 τ) (w154094 ℝ γ *ᵥ x) = v156560 τ x) ∧
  (∀ B, 1 ≤ B → w488775 B (w040329 τ) → w488775 (C * B ^ 2) τ) ∧ Eqv 1 τ τ ∧ ∀ τ' ∈ w499241 g,
    (∀ (B μ : ℝ) (A : v460876 g ℝ), 0 ≤ μ → w488775 B (w040329 τ) → w488775 B (w040329 τ') → (∀ x, v156560 τ' (A *ᵥ x) ≤ μ ^ 2 * v156560 τ x) →
      w488775 (C * B * μ) A) ∧ ∀ κ, 1 ≤ κ → Eqv κ τ τ' → Eqv κ τ' τ ∧ (∀ κ', κ ≤ κ' → Eqv κ' τ τ') ∧
      (∀ κ' τ'', 0 ≤ κ' → Eqv κ' τ' τ'' → Eqv (κ * κ') τ τ'') ∧ (∀ γ : w467740 g, Eqv κ (v089970 γ.1 τ) (v089970 γ.1 τ')) ∧
      (∀ B, w488775 B (w040329 τ) → w488775 (κ * B) (w040329 τ')) ∧
      ∀ (B : ℝ) (γ : w467740 g), τ' = v089970 γ.1 τ → w488775 B (w040329 τ) → w488775 (C * B * κ) γ.1 ∧ w488775 (C * B * κ) (γ⁻¹).1
def w667563 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ c : ℕ, c ≤ w299695.E 0 R₀ ∧
  ∀ (d : Type) [Fintype d] (h : MvPolynomial (Option d) ℤ) (X : ℝ), 2 ≤ X → v074912 X h →
  h ≠ 0 → MvPolynomial.X none ∣ h → ∃ (r ε : ℝ) (a : d → ℂ) (o : Option d → ℂ) (D : MvPolynomial (Option d) ℂ),
    let b := w617739 r a I
    0 < r ∧ 0 < ε ∧ (∀ y ∈ ball a ε, ∀ u ∈ v017302, eval (w617739 r y u) (w965520 h) ≠ 0) ∧
    (∀ o', eval o' D ≠ 0 → w953472 (w965520 h) b o') ∧ eval o D ≠ 0 ∧ (w095070 (w965520 h) b o).Finite ∧
    (w095070 (w965520 h) b o).Nonempty ∧ ((w095070 (w965520 h) b o).ncard : ℝ) ≤ X ∧ w615345 (w095070 (w965520 h) b o) (Real.exp (-X ^ c)) ∧
    ∀ m Q : ℕ, 0 < Q → m ≤ Q → w022443 (X ^ c + Real.log Q) (b + ((m : ℂ) / Q) • o)
def w843285 : Prop := ∀ (g c₀ : ℕ), ∀ R₀ : ℕ, w299695.w524132 R₀ → g ≤ R₀ → c₀ ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 4 R₀ ∧
  ∀ (d e : Type) [Fintype d] [Fintype e] (X : ℝ)
  (h : MvPolynomial (Option d) ℤ) (S : Set (w052118 (g + g) (Option d) e)) (Γ : Subgroup (w467740 (g + g)))
  (ρ : Bool → Γ →* w467740 g), 2 ≤ X → v074912 X h → MvPolynomial.X none ∣ h → w925139 (w965520 h) S Γ → w539166 S → IsConnected S →
  w036615 S Γ ρ → (∀ γ ∈ Γ, w217070 4 γ.1 1) → w080832 X S Γ → w864335 c₀ X S →
  ∃ r y n β w443008 T A a τ₀, w482298 (w965520 h) S Γ ρ X r y n β w443008 T ∧ w161820 c₀ ρ (w869194 S) A a τ₀ (X ^ c) ∧ X ≤ X ^ c ∧
    (∃ α : w467740 g, w488775 (Real.exp (X ^ c)) (w040329 (v089970 α.1 (τ₀ false)))) ∧
    ∀ i j, Eqv (Real.exp (X ^ c)) (τ₀ j) (v089970 (ρ j (T i)).1 (τ₀ j)) ∧
      ∀ b, w977758 (fun u => w701003 j (β i u).1) b → Eqv (Real.exp (X ^ c)) (τ₀ j) (sym b)

end w810138.w527224
