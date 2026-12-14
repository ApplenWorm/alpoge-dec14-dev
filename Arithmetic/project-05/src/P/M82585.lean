import P.M06603

noncomputable section

namespace w439130.v861911.v006515

open NumberField Height MvPolynomial Module

def w111896 (q D : ℕ) : Finset (Fin q →₀ ℕ) :=
  (Finset.Nat.antidiagonalTuple q D).map Finsupp.equivFunOnFinite.symm.toEmbedding

def w484190 : Prop :=
  ∀ q D : ℕ, (∀ μ : Fin q →₀ ℕ, μ ∈ w111896 q D ↔ μ.degree = D) ∧ (0 < q → (w111896 q D).card ≤ (D + 1) ^ (q - 1))

def w001801 : Prop :=
  v715517 → ∀ (q m : ℕ) (ι F : Type) [Fintype ι] [Field F] [CharZero F] (f : ι → MvPolynomial (Fin q) F),
    0 < q → (∀ a, (f a).IsHomogeneous m) →
    (∀ t : Fin q → AlgebraicClosure F, (∀ a, aeval t (f a) = 0) → t = 0) →
    ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous (w032286 q m) →
      g ∈ Submodule.span F (Set.range fun p : w111896 q (w032286 q m - m) × ι => monomial p.1.1 1 * f p.2)

def w379594 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F), (∀ b, (e b).IsHomogeneous D) →
    (∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D → g ∈ Submodule.span F (Set.range e)) →
    ∃ w996693 : w111896 q D → β, (Matrix.of fun μ ν : w111896 q D => (e (w996693 μ)).coeff ν).det ≠ 0

def w950019 : Prop :=
  ∀ (F : Type) [Field F] (q D : ℕ) (β : Type) (e : β → MvPolynomial (Fin q) F) (w996693 : w111896 q D → β),
    (∀ b, (e b).IsHomogeneous D) → ∀ g : MvPolynomial (Fin q) F, g.IsHomogeneous D →
      C (Matrix.of fun μ ν : w111896 q D => (e (w996693 μ)).coeff ν).det * g =
        ∑ μ, C (Matrix.vecMul (fun ν : w111896 q D => g.coeff ν)
          (Matrix.of fun μ ν : w111896 q D => (e (w996693 μ)).coeff ν).adjugate μ) * e (w996693 μ)

def w908721 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S κ : Type) [Fintype S] [DecidableEq S] [Fintype κ] (M : Matrix S S F)
    (c : κ → F), (∀ i j, M i j = 0 ∨ ∃ k, M i j = c k) → M.det ≠ 0 →
    logHeight (fun p : S × S => M.adjugate p.1 p.2) ≤
      ((Fintype.card S - 1 : ℕ) : ℝ) * logHeight c + 2 * finrank ℚ F * (Fintype.card S : ℝ) ^ 2

def w518830 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q D : ℕ) (x : Fin q → F),
    logHeight (fun μ : w111896 q D => eval x (monomial μ.1 (1 : F))) ≤ D * logHeight x

def w823169 : Prop :=
  v715517 → w484190 → w001801 → w379594 → w950019 → w908721 → w518830 →
    w118874

end w439130.v861911.v006515
