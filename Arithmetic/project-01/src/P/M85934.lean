module
public import P.M82343
public import P.M26075

@[expose] public section

noncomputable section
namespace w439130.V.v817492
open w351061 NumberField Height MvPolynomial w439130.V.w618655

def w211494 (E : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, v992012 (2 ^ 2 ^ g) (ρ i)) → ∀ (x : σ ⊕ ν → ℚ) (v : σ → σ ⊕ ν → ℚ), v732650 ρ x v →
      w536890 (E g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace ℚ → σ → σ ⊕ ν) (b : FinitePlace ℚ → σ → σ ⊕ ν),
        (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
        w449595 (w015344 x v) (fun I s => x (I s)) a b ≤ (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + E g

def w724852 : Prop := w211494 fun g => w719260 3 (10 ^ 15 * (g + 1) ^ 5)

def w983870 : Prop :=
  w015560 (fun g => w719260 3 (10 ^ 18 * (g + 1) ^ 10)) fun g => w719260 4 (10 ^ 18 * (g + 1) ^ 10)

end w439130.V.v817492
