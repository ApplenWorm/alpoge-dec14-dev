module
public import P.M24238

@[expose] public section

open Polynomial

namespace w439130.w966260.w451509

def w925430 : Prop :=
  ∀ f g k : ℤ[X], f = g * k → f ≠ 0 → w582993 g ≤ w332908 f.natDegree (w582993 f)

def w932932 : Prop :=
  ∀ f : ℤ[X], f ≠ 0 → 1 ≤ (f.map (Int.castRingHom ℂ)).mahlerMeasure

def w531043 : Prop :=
  ∀ (f g : ℤ[X]) (m n h : ℕ), f.natDegree ≤ m → g.natDegree ≤ n → w582993 f ≤ h → w582993 g ≤ h →
    (f.resultant g m n).natAbs ≤ w037786 m n h

def w394108 : Prop :=
  ∀ (n D : ℕ) (f : MvPolynomial (Fin n) ℤ), (∀ i, f.degreeOf i ≤ D) →
    w582993 (w190780 n D f) = w942585 f ∧ (w190780 n D f).natDegree ≤ (D + 1) ^ n ∧ (w190780 n D f = 0 → f = 0)

def w295497 : Prop :=
  ∀ (n D : ℕ) (f g k : MvPolynomial (Fin n) ℤ), f = g * k → f ≠ 0 → (∀ i, f.degreeOf i ≤ D) →
    w942585 g ≤ w332908 ((D + 1) ^ n) (w942585 f)

def w913134 : Prop :=
  Computable₂ w016447 ∧ Computable₂ w332908 ∧ Computable fun a : ℕ × ℕ × ℕ => w037786 a.1 a.2.1 a.2.2

end w439130.w966260.w451509
