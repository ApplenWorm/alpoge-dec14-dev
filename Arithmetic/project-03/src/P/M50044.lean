module
public import P.M48537

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

def w990337 {F : Type} [Field F] (k : ℕ) (α : F) : Fin (k + 1) → F := fun j => α ^ (j : ℕ)

def w029893 (k : ℕ) (P : Polynomial ℤ) : Fin (k + 1) → ℤ := fun j => P.coeff j

def w961236 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (α : F), w819823 (w990337 k α) ≤ k * w819823 ![α]

def w690174 : Prop :=
  ∀ (F : Type) [Field F] (σ : F →+* ℂ) (k : ℕ) (α : F) (P : Polynomial ℤ), P.natDegree ≤ k →
    Polynomial.aeval (σ α) P = ∑ j, σ (w990337 k α j) * (w029893 k P j : ℂ)

def w852658 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k →
    1 ≤ (P.map (Int.castRingHom ℂ)).mahlerMeasure ∧
      w646365 (w029893 k P) ≤ 2 ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def w950716 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P.natDegree ≤ k → ∀ a β : ℂ, Polynomial.aeval β P = 0 →
    ‖Polynomial.aeval a P‖ ≤ ‖a - β‖ * 2 ^ k * max 1 ‖a‖ ^ k * (P.map (Int.castRingHom ℂ)).mahlerMeasure

def w119517 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* ℂ) (α : F),
    max 1 ‖σ α‖ ≤ Real.exp ((Module.finrank ℚ F : ℝ) * w819823 ![α])

def w213007 : Prop :=
  ∀ (k : ℕ) (P : Polynomial ℤ), P ≠ 0 → P.natDegree ≤ k → ∀ a b : ℂ, Polynomial.aeval a P = 0 →
    Polynomial.aeval b P = 0 → a ≠ b →
      Real.exp (-((k : ℝ) * (k + 2))) * (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ (-(k : ℝ)) ≤ ‖a - b‖

def w565546 (A : ℕ → ℕ → ℕ → ℕ) (k d t : ℕ) : ℕ := A (k + 1) d t * (k + 1) + k * d + 2 * k * (k + 2) + 1

end w439130.v447140.v804606
