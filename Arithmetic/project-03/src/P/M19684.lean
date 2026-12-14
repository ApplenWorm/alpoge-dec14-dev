module
public import P.M63948

@[expose] public section

namespace w439130.w611278.v276569

open MvPolynomial w439130.w611278

def w863826 : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (w935068 g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (w277345 g * (q.natDegree - i))) ∧
      ∀ τ, w137641 τ →
        (q.map (aeval (R := ℚ) (w667951 M τ)).toRingHom).eval (w593078 M τ f) = 0

def w470219 : Prop :=
  w863826 → w451552

end w439130.w611278.v276569
