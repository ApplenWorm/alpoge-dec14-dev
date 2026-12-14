module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

def w002986 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (4 * g + 4)

def w734277 (g : ℕ) : ℕ := (4 * (g + 1)) ^ (8 * g + 8)

def w430017 : Prop := ∀ (E : w198150) (g : ℕ) (x : E.K), w854558 g E.y x →
  ∃ (a : MvPolynomial E.τ ℤ) (W : Polynomial (MvPolynomial E.τ ℤ)), v992012 g a ∧ aeval E.y a ≠ 0 ∧ W.Monic ∧
    W.natDegree ≤ g ∧ (∀ k, v992012 (g * g) (W.coeff k)) ∧ W.eval₂ (aeval E.y).toRingHom (aeval E.y a * x) = 0

def w328914 : Prop := ∀ (σ : Type) (g k : ℕ) (W : Polynomial (MvPolynomial σ ℤ)), W.Monic →
  (∀ i, v992012 g (W.coeff i)) → ∀ j, v992012 ((g + 1) * k) ((Polynomial.X ^ k %ₘ W).coeff j)

def w825464 : Prop := ∀ (α β σ : Type) [Fintype α] [Fintype β] [Fintype σ] (s : ℕ)
  (c : α → β → MvPolynomial σ ℤ), (∀ a b, v992012 s (c a b)) →
  2 * Fintype.card β * (s + 1) ^ Fintype.card σ < Fintype.card α →
    ∃ ξ : α → ℤ, ξ ≠ 0 ∧ (∀ a, (ξ a).natAbs ≤ Fintype.card α * 2 ^ s) ∧ ∀ b, ∑ a, ξ a • c a b = 0

def w027337 : Prop := w328914 → w825464 →
  ∀ (σ κ K : Type) [Fintype σ] [Fintype κ] [Field K] (g : ℕ) (y : σ → K) (z : κ → K)
    (a : κ → MvPolynomial σ ℤ) (W : κ → Polynomial (MvPolynomial σ ℤ)),
    Fintype.card σ < Fintype.card κ → Fintype.card κ ≤ g → (∀ l, v992012 g (a l) ∧ aeval y (a l) ≠ 0) →
    (∀ l, (W l).Monic ∧ (W l).natDegree ≤ g ∧ ∀ i, v992012 (g * g) ((W l).coeff i)) →
    (∀ l, (W l).eval₂ (aeval y).toRingHom (aeval y (a l) * z l) = 0) → w536890 (w734277 g) z

def w194803 : Prop := ∀ G G', Lift G G' → ∀ g, w734277 g ≤ G' g

def w808892 : Prop := w430017 → w328914 → w825464 → w027337 → w194803 → w625959

end w439130.V.w618655.v074912
