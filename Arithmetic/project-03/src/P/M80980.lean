module
public import Mathlib

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

variable {R : Type} [CommRing R]

def w295056 (u : R[X][Y]) : R[X][Y] :=
  Bivariate.swap (derivative (Bivariate.swap u))

def w076590 (G u : R[X][Y]) : R[X][Y] :=
  derivative G * w295056 u - w295056 G * derivative u

def w134753 (G d a : R[X][Y]) : R[X][Y] :=
  d * w076590 G a - a * w076590 G d

abbrev v126896 (d : ℕ) : Type := {q : Fin (d + 1) × Fin (d + 1) // q.1.val + q.2.val ≤ d}

def w548488 {d : ℕ} (A : v126896 d → R) : R[X][Y] :=
  ∑ q : v126896 d, monomial q.1.2.val (monomial q.1.1.val (A q))

def w984790 (d : ℕ) (u : R[X][Y]) (q : v126896 d) : R :=
  (u.coeff q.1.2.val).coeff q.1.1.val

def w332808 {n : ℕ} (A : v126896 n → R) : R[X][Y] :=
  Y ^ n + w548488 fun q => if q.1.2.val < n then A q else 0

def w693289 {α : Type} [DecidableEq α] {d : ℕ} (L : α → v126896 d → R) (v : α → R[X][Y]) : Prop :=
  ∀ a b, ∑ q, L a q * w984790 d (v b) q = if a = b then 1 else 0

def w460232 (R : Type) [CommRing R] (n : ℕ) (a : Fin (n + 1) × Fin (n - 1)) : R[X][Y] :=
  monomial a.2.val (monomial a.1.val 1)

end w439130.w250134
