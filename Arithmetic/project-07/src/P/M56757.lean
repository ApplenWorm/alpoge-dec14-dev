module
public import P.M81247

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w233111
open Polynomial NumberField Height Module

abbrev w039395 (M : ℕ) := MvPolynomial (Fin M) ℚ

abbrev w034115 (M n : ℕ) := MvPolynomial (Fin n) (w039395 M)

abbrev w013625 (M n : ℕ) := MvPolynomial (Fin n) (w034115 M n)

def w252984 (M : ℕ) : (w039395 M)[X] := X ^ M + ∑ i : Fin M, C (MvPolynomial.X i) * X ^ (i : ℕ)

def w037055 {F : Type} [Field F] {M : ℕ} (b : Fin M → F) : F[X] := X ^ M + ∑ i : Fin M, C (b i) * X ^ (i : ℕ)

def w764572 (M : ℕ) : w039395 M := resultant (w252984 M) (derivative (w252984 M))

def w926508 {M n : ℕ} (i : Fin n) : w013625 M n := MvPolynomial.C (MvPolynomial.X i)

def w171756 {M n : ℕ} (i : Fin n) : w013625 M n := MvPolynomial.X i

def w634461 (M n N : ℕ) : Ideal (w013625 M n) :=
  Ideal.span (Set.range fun i : Fin n =>
    w171756 i ^ N - ((w252984 M).map (algebraMap (w039395 M) (w013625 M n))).eval (w926508 i))

section Eval
variable {F : Type} [Field F] [CharZero F] {M n : ℕ}

def w515256 (b : Fin M → F) : w039395 M →+* F := MvPolynomial.eval₂Hom (algebraMap ℚ F) b

def w280736 (b : Fin M → F) (t : Fin n → F) : w034115 M n →+* F := MvPolynomial.eval₂Hom (w515256 b) t

def w437874 (b : Fin M → F) (t y : Fin n → F) : w013625 M n →+* F := MvPolynomial.eval₂Hom (w280736 b t) y

end Eval

def w485556 {F : Type} [Field F] [NumberField F] {M n : ℕ} (N : ℕ) (C₁ ε C : ℝ) (b : Fin M → F)
    (t y : Fin n → F) : Prop :=
  v739766 N M * ∑ i, w313817 (w037055 b) (t i) ≤
    C₁ * (∑ j, logHeight₁ (b j) + n * finrank ℚ F) +
      ε * (∑ j, logHeight₁ (b j) + ∑ i, logHeight₁ (t i) + ∑ i, logHeight₁ (y i)) +
        C * (1 + Real.log |(discr F : ℝ)|)

end w439130.w642147.Frame.w233111
