module
public import P.M25666
public import P.M11383

@[expose] public section

namespace w387988.v752461

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

def w341627 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    w709496 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = w709496 k p v τ

def w032589 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ w012249 p) ∧
      w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β

def w673922 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → IsUnit s → σ (w996617 p) = w996617 p ^ s.val →
    w935909 p p (fun τ => w258430 k p * w709496 k p v τ) β →
    w935909 p p (fun τ => w258430 k p * w709496 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def w964972 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (τ : ℍ),
    w709496 0 p v τ ^ 2 = (w949631 τ - 1728) * w709496 1 p v τ ∧
      w709496 0 p v τ ^ 3 = w949631 τ * (w949631 τ - 1728) * w709496 2 p v τ

def w786731 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, w102959 p a τ ≠ w102959 p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ w012249 p ∧ β' n ∈ w012249 p) ∧
      w935909 p A (fun τ => p ^ m * w579167 p a b τ) β ∧
      w935909 p A (fun τ => p ^ m / w579167 p a b τ) β'

def w198060 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 37 ≤ p → μ.card ≤ 6 → v830477 μ →
    IsUnit M'.det →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def w079657 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact (1 < p)], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), w437322 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (w437322 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ w012249 p, β n = l * c) ∧
      w935909 p A (fun τ => (w437322 k p l (g • τ)).coeff m) β

def w842261 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    w102959 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * w102959 p v τ

def w323510 : Prop :=
  ∀ (p : ℕ) [Fact (1 < p)], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      w935909 p p (fun τ => w258430 0 p * w709496 0 p ![s, -1] τ) β →
      w935909 p p (fun τ => w258430 0 p * w709496 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (w996617 p ^ s.val - w996617 p ^ s'.val)

end w387988.v752461
