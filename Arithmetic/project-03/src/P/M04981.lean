module
public import P.M81153

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w265599

open MvPolynomial w439130.V.w618655 Fintype

def v015178 {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def w527292 : Prop := w824930 → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (w364882.w978860 (z ∘ b)) (z k)) →
  IsIntegrallyClosed (w364882.w978860 z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (v015178 rel B e)})

def w171121 : Prop := ∀ G, w767388 G → w364882.v849713 G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, v992012 g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ w364882.w021699 ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ v992012 (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end w439130.w611278.w960669.w265599
