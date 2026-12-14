module

public import P.M48087
public import P.M99317
public import Mathlib.LinearAlgebra.Matrix.Block
public import P.M32865

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

variable {g : ℕ}

def w886277 (g : ℕ) (k : ℤ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (w606751.w153885.w775076 g k).choose

theorem w341056 (k : ℤ) : w886277 g k ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (w606751.w153885.w775076 g k).choose_spec.1

theorem w375037 (k : ℤ) (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    w412481 (w886277 g k) τ = τ + Matrix.single 0 0 (k : ℂ) :=
  (w606751.w153885.w775076 g k).choose_spec.2 τ

open Classical in
def w223074 (U : Matrix (Fin g) (Fin g) ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  if h : IsUnit U.det then (w606751.w153885.w812679 g U h).choose else 1

theorem w134398 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det) :
    w223074 U ∈ symplecticGroup (Fin g) ℤ := by
  rw [w223074, dif_pos hU]
  exact (w606751.w153885.w812679 g U hU).choose_spec.1

theorem w591880 {U : Matrix (Fin g) (Fin g) ℤ} (hU : IsUnit U.det)
    (τ : Matrix (Fin g) (Fin g) ℂ) :
    w412481 (w223074 U) τ = (U.map ((↑) : ℤ → ℂ))ᵀ * τ * U.map ((↑) : ℤ → ℂ) := by
  rw [w223074, dif_pos hU]
  exact (w606751.w153885.w812679 g U hU).choose_spec.2 τ

def w648755 (g : ℕ) : Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℤ :=
  (w606751.w153885.w846762 g).choose

theorem w245621 : w648755 g ∈ symplecticGroup (Fin (g + 1)) ℤ :=
  (w606751.w153885.w846762 g).choose_spec.1

theorem w274844 (τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) :
    (w834333 (w648755 g) τ).det = τ 0 0 :=
  ((w606751.w153885.w846762 g).choose_spec.2 τ).1

theorem w991188 {τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ} (h : τ 0 0 ≠ 0) :
    w412481 (w648755 g) τ = w452761 τ :=
  ((w606751.w153885.w846762 g).choose_spec.2 τ).2 h

end w439130.w611278
