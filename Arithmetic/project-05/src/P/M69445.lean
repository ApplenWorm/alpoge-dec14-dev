module
public import P.M74903
public import P.M95185
public import P.M69341

@[expose] public section

namespace w387988.w514921

open Polynomial w351061

def w671162 : Prop :=
  ∃ D₀ : ℕ, ∀ (D : ℕ) (a₀ : ℚ) (a : Fin D → ℚ), D₀ ≤ D → (∀ i, a i ≠ 0) →
    ∃ T : Finset (Fin D), ¬ IsSquare (a₀ + ∑ i ∈ T, a i)

def w026973 : Prop :=
  ∀ r : ℕ, ∃ M : ℕ, ∀ f : ℚ[X], ¬ IsSquare f → f.natDegree ≤ r →
    ¬ ∀ i : ℕ, i < M → IsSquare (f.eval (i : ℚ))

def w381983 : Prop :=
  ∀ n N : ℕ, 2 ≤ n → n < N → ∀ F : MvPolynomial (Fin n) ℤ, F.IsHomogeneous N → w209013 F →
    ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ), G ≠ 0 ∧ G.IsHomogeneous e ∧ ¬ F ∣ G ∧
      ∀ x : Fin n → ℤ, (MvPolynomial.eval x F = 1 ∨ MvPolynomial.eval x F = -1) →
        MvPolynomial.eval x G = 0

def w536274 : Prop := w638348 → w671162

def w698445 : Prop := w387988.w814531 → w026973

def w520822 : Prop := w477406 → w381983

end w387988.w514921
