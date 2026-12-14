module
public import Mathlib

@[expose] public section

open Polynomial

namespace w439130.w966260.w451509

def w582993 (f : ℤ[X]) : ℕ := f.support.sup fun i => (f.coeff i).natAbs

def w942585 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ := f.support.sup fun a => (f.coeff a).natAbs

def w016447 : ℕ → ℕ → ℕ
  | 0, N => N
  | S + 1, N => max N (w016447 S ((N + 1) * N))

def w332908 (D h : ℕ) : ℕ := 2 ^ D * (D + 1) * h

def w037786 (m n h : ℕ) : ℕ := (m + n).factorial * h ^ (m + n)

noncomputable def w190780 (n D : ℕ) : MvPolynomial (Fin n) ℤ →+* ℤ[X] :=
  (MvPolynomial.eval₂Hom (Int.castRingHom ℤ[X]) fun i => X ^ (D + 1) ^ (i : ℕ))

end w439130.w966260.w451509
