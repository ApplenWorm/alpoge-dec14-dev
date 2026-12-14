module
public import P.M81153

@[expose] public section

noncomputable section

namespace w439130.w611278.w960669.w824930

open MvPolynomial Module Fintype

def w734535 : Prop := ∀ (K κ σ : Type) [Field K] [CharZero K] [Fintype κ] [Fintype σ]
  (z : κ → K) (t : σ → κ) (q : Ideal (MvPolynomial κ ℚ)) (f : MvPolynomial σ ℚ),
  AlgebraicIndependent ℚ (z ∘ t) → (∀ k, IsIntegral (w364882.w978860 (z ∘ t)) (z k)) →
  IsIntegrallyClosed (w364882.w978860 z) → q.IsPrime → RingHom.ker (aeval (R := ℚ) z) ≤ q → Prime f →
  q.comap (rename t) = Ideal.span {f} →
    ∃ π ∈ q, ∀ a ∈ q, ∃ s ∉ q, ∃ b, s * a - b * π ∈ RingHom.ker (aeval (R := ℚ) z)

def w088171 : Prop := ∀ (L κ μ : Type) [Field L] [Fintype κ] [DecidableEq κ] (r : μ → κ → L) (n : ℕ)
  (V : Submodule L (κ → L)), n ≤ card κ → (∀ v : κ → L, (∀ i, ∑ j, r i j * v j = 0) → v ∈ V) →
  finrank L V ≤ n →
    ∃ (B : Finset κ) (e : B → μ), B.card + n = card κ ∧ (Matrix.of fun i j : B => r (e i) j).det ≠ 0

def w286982 : Prop := ∀ (σ : Type) (f : MvPolynomial σ ℚ), Prime f → ∃ j, ¬ f ∣ pderiv j f

end w439130.w611278.w960669.w824930
