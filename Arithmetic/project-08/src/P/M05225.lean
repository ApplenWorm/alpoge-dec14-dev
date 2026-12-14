module
public import P.M45999
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

section Flow
variable {A : Type} [Field A] {g : ℕ}

def w761390 (D : Fin g → A → A) {m : ℕ} (a : Fin m → Fin g) (f : A) : A := (List.ofFn a).foldr (fun b x => D b x) f

def w578592 (D : Fin g → A → A) (f : A) (m : ℕ) : MvPolynomial (Fin g) A :=
  MvPolynomial.C ((m.factorial : A)⁻¹) *
    ∑ a : Fin m → Fin g, (∏ i, MvPolynomial.X (a i)) * MvPolynomial.C (w761390 D a f)

def v239065 (D : Fin g → A → A) (f : A) : PowerSeries (MvPolynomial (Fin g) A) := PowerSeries.mk (w578592 D f)

def w363536 (t : Fin g → A) (κ : Fin g) : A := (∏ j, ((((κ : ℕ) + 1 : ℕ) : A) - t j)) / ∏ j, (-t j)

def w366583 (D : Fin g → A → A) (f : A) (n : ℕ) : MvPolynomial (Fin g) A :=
  (Matrix.of fun i j : Fin n => w578592 D f ((i : ℕ) + j + 1)).det

end Flow

section w711835
variable {k : Type} [Field k] {g : ℕ}

def w630355 (v : Fin g → k) (H : MvPolynomial (Fin g) k) : (MvPolynomial (Fin g) k)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) H

def w056944 (n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  resultant (w630355 v H₁) (w630355 v H₂) n n

def w373309 {l : ℕ} (n : ℕ) (v : Fin g → k) (H₁ : MvPolynomial (Fin g) k) (H : Fin l → MvPolynomial (Fin g) k) :
    Fin (n * l) → MvPolynomial (Fin g) k :=
  fun κ => w056944 n v H₁ (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j)

def w658306 (Ω : Type) [Field Ω] [Algebra k Ω] (W : Submodule k (Fin g → k)) : Submodule Ω (Fin g → Ω) :=
  Submodule.span Ω ((fun w : Fin g → k => fun i => algebraMap k Ω (w i)) '' (W : Set (Fin g → k)))

def w031826 (H : MvPolynomial (Fin g) k) (w : Fin g → k) : Prop :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H = H

end w711835

end w439130.w843312
