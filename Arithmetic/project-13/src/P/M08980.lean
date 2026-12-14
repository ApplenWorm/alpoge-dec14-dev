import P.M09725
import P.M70210

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w042895
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w439130.v896959 w439130.w000119

def w599952 (r : ℕ) : w000119.w667447 r → w966525 r :=
  Sum.elim (fun i => Sum.inl ((5 : Fin 10).succAbove i)) Sum.inr

def w771717 (r : ℕ) : ℕ → w966525 r
  | 0 => .inl 7
  | _ + 1 => .inl 0

def w752526 (q s l m κ : ℕ) : ℕ → ℕ
  | 0 => w798814 s l m
  | _ + 1 => w318563 1 q s l m κ 1

def w328949 {R : Type} [CommRing R] {q : ℕ} (g₀ : R) (θ : Fin q → R) : MvPolynomial (Fin 2) R :=
  C g₀ * ∏ v, (X 1 - C (θ v) * X 0)

def w399591 : Prop :=
  ∀ q s l m κ r k : ℕ, w149250 q s l m κ → 1 ≤ q → 2 ≤ r → 5 * s + 2 ≤ l →
      w336478 1 q r s l m κ ≤ k →
    ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ (g₀ : v608917 p) (θ : Fin q → v608917 p) (s₀ n₀ M : v608917 p),
        IsUnit g₀ →
      Function.Injective (fun v => (θ v).coeff 0) → IsUnit s₀ → IsUnit n₀ → IsUnit M →
      ∀ τ : w966525 r → ℝ, (∀ x, 0 ≤ τ x) →
      ∃ E : ℕ, w199037 p (fun _ : w966525 r => m + 1) (w080701.w702044 p) (X (.inl 0) ^ E) ∈
        w793878 p (m + 1) k (w597723 r (w182598 q m) (w328949 g₀ θ) s₀ n₀ M) (w771717 r)
          (w752526 q s l m κ) τ (w911179 1 q r s l m κ (τ ∘ w599952 r)) 2

end w439130.w906888.w042895
