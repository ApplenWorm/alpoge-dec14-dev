module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace w920300.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def v599770 (v : Fin 3) : ℝ := 1 - A v

def w868153 : ℝ := (∑ v, v599770 v * Real.log (v599770 v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def v593690 (x : ℝ) : ℝ := max 0 (x - ∑ v, |v599770 v - (ev x v : ℝ) * x|) / 2

def w625294 (r : ℕ) : ℕ := (r + 2).choose 3

def v253188 : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def w181017 : ℝ := 14 / 25

def w416749 : ℝ := 6 / 25

def w302917 : ℝ := 4 / 25

def w439279 (σ τ : ℝ) : ℝ := w181017 + w416749 * (σ + τ) + w302917 * σ * τ

def det : ℝ := w181017 * w302917 - w416749 ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (v599770 v * A v)

def v514491 (v : Fin 3) : ℝ[X] :=
  match v253188 v with
  | some t => Polynomial.C ((w181017 + w416749 * t) / la v) + Polynomial.C ((w416749 + w302917 * t) / la v) * X
  | none => Polynomial.C (w416749 / la v) + Polynomial.C (w302917 / la v) * X

def v056575 (v : Fin 3) : ℝ[X] :=
  match v253188 v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def w153882 : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C w181017 + Polynomial.C w416749 * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C w416749 + Polynomial.C w302917 * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def w305943 (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((w153882 ^ r).coeff j).coeff i

def w056814 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * v514491 v ^ (r - (l : ℕ)) *
    v056575 v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def w553413 (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((w305943 r)⁻¹ *ᵥ y)

def w070193 {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def w140787 {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match v253188 v with
  | some t => w070193 r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def v996149 {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  w140787 r v *ᵥ Z

def w934137 {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end w920300.Filter
