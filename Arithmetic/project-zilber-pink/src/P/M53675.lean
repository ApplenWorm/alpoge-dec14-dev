import P.M58304
import P.M98841
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def w300439 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ C : ℕ, C ≤ w299695.E 1 R₀ ∧
  ∀ (P : Set ℂ) (ρ Y : ℝ) (t : ℂ) (k : ℕ), P.Finite → P.Nonempty → w615345 P ρ → 1 ≤ Y →
  (P.ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ → t ∈ w717044 P ρ → C * Y ^ 2 ≤ k → w175802 (w092135 P) k t 0
def w976485 : Prop := ∀ R₀ : ℕ, w299695.w524132 R₀ → ∃ C : ℕ, C ≤ w299695.E 2 R₀ ∧
  ∀ (g : ℕ) (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ)
  (S : Set (w052118 g d e)) (Γ : Subgroup (w467740 g)) (b o : d → ℂ) (ρ Y : ℝ), w925139 h S Γ → w539166 S → (w095070 h b o).Finite →
  (w095070 h b o).Nonempty → w615345 (w095070 h b o) ρ → 1 ≤ Y → ((w095070 h b o).ncard : ℝ) ≤ Y → Real.exp (-Y) ≤ ρ →
  w080832 Y S Γ → (∃ q, (b, q) ∈ S) →
  (∀ q q', (b, q) ∈ S → (b, q') ∈ S → JoinedIn (w628036 S b o Set.univ) (0, q) (0, q')) →
  ∃ (a : w901829 g) (k : ℕ), a.v014755 ∧ a.c = 0 ∧ ρ ≤ a.R ∧ (k : ℝ) ≤ C * Y ^ 3 ∧
    (∀ t ∈ ball (0 : ℂ) a.R, ∃ ξ, (b + t • o, (a.β t, ξ)) ∈ S) ∧
    Submonoid.closure {γ : Γ | w175802 v393366 k a (a.map (w177209 γ.1))} = ⊤ ∧
    ∀ q, (b, q) ∈ S → ∃ γ ∈ Γ, ∃ a', w175802 v393366 k a a' ∧ a'.β a'.c = w177209 γ q.1

end w810138.w527224
