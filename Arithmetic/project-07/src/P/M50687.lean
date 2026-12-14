module
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

noncomputable section
namespace w439130.w979832.v174840
open MvPolynomial

def w016492 : Prop := ∀ (m : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (H : MvPolynomial (Fin m) ℚ), I.IsPrime →
  ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I) ≤ 2 → H ∉ I →
    ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ (I ⊔ Ideal.span {H})) ≤ 1

def w887363 : Prop := ∀ (m : ℕ) (F : MvPolynomial (Fin m) ℚ), Irreducible F →
  (Ideal.span {F}).IsPrime ∧ ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ Ideal.span {F}) = (m - 1 : ℕ)

def w045757 {m k : ℕ} (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ) :
    Ideal (MvPolynomial (Fin (m + k)) ℚ) :=
  Ideal.map (rename (Fin.castAdd k)) I ⊔
    Ideal.span (Set.range fun i => X (Fin.natAdd m i) - rename (Fin.castAdd k) (P i))

def w244365 : Prop := ∀ (m k : ℕ) (I : Ideal (MvPolynomial (Fin m) ℚ)) (P : Fin k → MvPolynomial (Fin m) ℚ),
  ((w045757 I P).IsPrime ↔ I.IsPrime) ∧
    ringKrullDim (MvPolynomial (Fin (m + k)) ℚ ⧸ w045757 I P) = ringKrullDim (MvPolynomial (Fin m) ℚ ⧸ I)

end w439130.w979832.v174840
