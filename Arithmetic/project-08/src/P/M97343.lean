module
public import P.M52362

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

abbrev w827966 (n : ℕ) : Type := MvPolynomial (Fin (n + 1) × Fin (n + 1)) ℚ

def w029893 {F : Type} [CommRing F] (n : ℕ) (G : F[X][X]) : Fin (n + 1) × Fin (n + 1) → F :=
  fun p => (G.coeff p.2).coeff p.1

def w728699 {F : Type} [Field F] [CharZero F] {n : ℕ} (I : Ideal (w827966 n)) (f : w827966 n)
    (ρ : Fin (n + 1) × Fin (n + 1) → F) : Prop :=
  (∀ p ∈ I, MvPolynomial.aeval ρ p = 0) ∧ MvPolynomial.aeval ρ f ≠ 0

abbrev w286863 {n : ℕ} (℘ : Ideal (w827966 n)) [℘.IsPrime] : Type := FractionRing (w827966 n ⧸ ℘)

def w005213 {n : ℕ} (℘ : Ideal (w827966 n)) [℘.IsPrime] : (w286863 ℘)[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1),
    C (C (algebraMap (w827966 n ⧸ ℘) (w286863 ℘) (Ideal.Quotient.mk ℘ (MvPolynomial.X p)))) *
      C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

end w439130.w843312
