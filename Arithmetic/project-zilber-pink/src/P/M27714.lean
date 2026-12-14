import P.M58596

set_option autoImplicit false
noncomputable section
namespace w581521.w234091
open Matrix Complex MvPolynomial w581521.w063846
open w810138 (w478944)
open w810138.F (w357546)

structure w776886 (D : w063846) (M : ℕ) (Λ : Subgroup (w473129 D.n)) (k : ℕ) {κ : Type} [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ) : Prop where
  w357546 : 0 < k ∧ 0 < M ∧ 3 ∣ M ∧ v568754.w049370 D M Λ ∧ ∀ i, (fun y => θ y i) ∈ D.w414667 ∧ v568754.w403676 D Λ k fun y => θ y i
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, w478944 (θ y) (θ y') → y' ∈ w059429 (D.w499190 M) {y}
  w729444 : ∀ y, D.w676963 y → ∀ s : ℂ, (∀ i, deriv (fun t => θ (y t) i) 0 = s * θ (y 0) i) →
    ∀ i, deriv (fun t => D.co D.y₀ (y t) i) 0 = 0
  w749805 : ∀ x ∈ D.X, ∃ (j : ℕ) (h : MvPolynomial κ ℂ), 0 < j ∧ h.IsHomogeneous j ∧ eval (θ x) h ≠ 0 ∧ ∀ ε : ℝ, 0 < ε →
    ∃ K ⊆ D.X, IsCompact K ∧ ∀ y ∈ D.X, ε * ‖θ y‖ ^ j ≤ ‖eval (θ y) h‖ → θ y ≠ 0 → y ∈ w059429 Λ K
def w150221 : Prop := ∀ (D : w063846) M Λ k (κ : Type) [Fintype κ] (θ : w295602 D.n ℝ → κ → ℂ), w776886 D M Λ k θ →
  ∀ W, w056596 D M W → w810138.F.v556251 D.X (w357546 θ) W
def w446559 : Prop := w335149 fun D D' E e => ∀ M Λ Λ' k k' (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : w295602 D.n ℝ → κ → ℂ)
  (θ' : w295602 D'.n ℝ → κ' → ℂ), w776886 D M Λ k θ → w776886 D' M Λ' k' θ' → ∃ w423454, w776886 E M w423454 (k * k')
    (w228768 e (fun x (I : Fin k' → κ) => ∏ j, θ x (I j)) fun x (I : Fin k → κ') => ∏ j, θ' x (I j))
def w681343 : Prop := w159674 fun _ D ρ π => ∀ T, w799837 ρ π T → ∀ M, 0 < M → 3 ∣ M → ∃ (Λ : Subgroup (w473129 D.n)) (k : ℕ) (κ : Type)
  (_ : Fintype κ) (θ : w295602 D.n ℝ → κ → ℂ), w776886 D M Λ k θ ∧ ∀ σ y y' u, T.w180751 σ y y' u → ∃ A : Matrix κ κ ℂ,
    ∀ x' ∈ D.X, ∃ x, T.w202300 σ u M x x' ∧ w478944 (fun i => σ (θ x i)) (A *ᵥ θ x')
end w581521.w234091
