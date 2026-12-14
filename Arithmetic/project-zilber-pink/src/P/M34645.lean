import P.M76459

set_option autoImplicit false
namespace w399838.K.w536022
open MvPolynomial w581521.W

def w902830 (N : ℕ → ℕ → ℕ) : Prop := ∀ (e Δ : ℕ) (A κ : Type) [Fintype κ] (X : Set A) (z : A → κ → ℂ),
  (∀ j j' (P P' : MvPolynomial κ ℂ), P.IsHomogeneous j → P'.IsHomogeneous j' → (∀ y ∈ X, eval (z y) (P * P') = 0) →
    (∀ y ∈ X, eval (z y) P = 0) ∨ ∀ y ∈ X, eval (z y) P' = 0) →
  (∀ j n (P : Fin n → MvPolynomial κ ℂ), (∀ i, (P i).IsHomogeneous j) →
    LinearIndependent ℂ (fun i (y : X) => eval (z y) (P i)) → n ≤ Δ * (j + 1) ^ e) →
  (∃ L : Matrix (Fin (e + 1)) κ ℂ, v658437 X fun y => L.mulVec (z y)) → ∃ (δ : ℕ) (𝒟 : MvPolynomial κ ℂ), δ ≤ Δ * (e + 1) ^ e ∧
    𝒟.IsHomogeneous δ ∧ (∃ y ∈ X, eval (z y) 𝒟 ≠ 0) ∧ ∀ k f i (P Q : MvPolynomial κ ℂ), Int X Set.univ k f z →
      P.IsHomogeneous (i + k) → Q.IsHomogeneous i → (∃ y ∈ X, eval (z y) Q ≠ 0) → (∀ y ∈ X, f y * eval (z y) Q = eval (z y) P) →
        ∃ (m : ℕ) (d : Fin m → ℕ) (c R : Fin m → MvPolynomial κ ℂ), (∀ a, d a ≤ N e Δ ∧ d a ≤ k ∧ (c a).IsHomogeneous (k - d a) ∧
          (R a).IsHomogeneous (δ + d a) ∧
            Int {y ∈ X | eval (z y) 𝒟 ≠ 0} Set.univ (d a) (fun y => eval (z y) (R a) / eval (z y) 𝒟) z) ∧
          ∀ y ∈ X, eval (z y) Q ≠ 0 → f y * eval (z y) 𝒟 = ∑ a, eval (z y) (c a) * eval (z y) (R a)

end w399838.K.w536022
