import Mathlib
import P.M22590
import P.M98368
import P.M52144
import P.M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.J

open UpperHalfPlane ModularForm
open scoped MatrixGroups

noncomputable section

def v785893 (g : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ d : ℤ, (∀ i j, d ∣ g i j) → IsUnit d

def v046139 (g : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Int.gcd (Int.gcd (g 0 0) (g 0 1) : ℤ) (Int.gcd (g 1 0) (g 1 1) : ℤ)

def v201174 (N : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![N, 0; 0, 1]

def w827608 (a b c κ : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![κ, -c; a, κ + b]

def w181868 : Prop :=
  ∀ (m : ℕ) (f : ModularForm 𝒮ℒ ((12 * m : ℕ) : ℤ)), ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
    ∀ τ : ℍ, f τ = discriminant τ ^ m * P.eval (w796585 τ)

def w108132 : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : Polynomial (Polynomial ℂ), Φ ≠ 0 ∧
    ∀ x y : ℂ, Polynomial.evalEval x y Φ = 0 ↔ w528275 N x y

def w507425 : Prop := w181868 ∧ w108132

def w291593 : Prop :=
  ∀ g : Matrix (Fin 2) (Fin 2) ℤ, v785893 g → 0 < g.det →
    ∃ γ γ' : SL(2, ℤ),
      g = (γ' : Matrix (Fin 2) (Fin 2) ℤ) * v201174 g.det * (γ : Matrix (Fin 2) (Fin 2) ℤ)

def w719785 : Prop :=
  ∀ (g : Matrix (Fin 2) (Fin 2) ℤ) (z w : ℂ), z ∈ v017302 → w626052 g z w →
    w528275 (g.det / (v046139 g : ℤ) ^ 2).toNat (w478872 z) (w478872 w)

def w387937 : Prop :=
  ∀ (N : ℕ) (z w : ℂ), z ∈ v017302 → w ∈ v017302 → w528275 N (w478872 z) (w478872 w) →
    ∃ g : Matrix (Fin 2) (Fin 2) ℤ, v785893 g ∧ g.det = (N : ℤ) ∧ w626052 g z w

def w071353 : Prop := w719785 ∧ w387937

def w446259 : Prop := ∀ (N : ℕ) (x y : ℂ), w528275 N x y → w528275 N y x

def w433064 : Prop :=
  ∀ (N M : ℕ) (x y w : ℂ), w528275 N x y → w528275 M y w → ∃ K : ℕ, w528275 K x w

def w834119 : Prop := ∀ (N : ℕ) (x y : ℂ), w528275 N x y → (w974330 x ↔ w974330 y)

def w684487 : Prop := w446259 ∧ w433064 ∧ w834119

def w284355 : Prop :=
  ∀ (τ : ℂ) (a b c κ : ℤ), τ ∈ v017302 → a ≠ 0 →
    (a : ℂ) * τ ^ 2 + (b : ℂ) * τ + (c : ℂ) = 0 →
    (∀ d : ℤ, d ∣ a → d ∣ b → d ∣ c → IsUnit d) → (2 * κ + b = 2 ∨ 2 * κ + b = 3) →
      w626052 (w827608 a b c κ) τ τ ∧ v785893 (w827608 a b c κ) ∧
        max 2 ((|b ^ 2 - 4 * a * c| : ℤ) / 4 : ℝ) ≤ ((w827608 a b c κ).det : ℝ) ∧
          (w827608 a b c κ).det ≤ |b ^ 2 - 4 * a * c|

def w935334 : Prop := ∀ x : ℂ, w974330 x ↔ ∃ N : ℕ, 2 ≤ N ∧ w528275 N x x

def w446355 : Prop :=
  ∀ x : ℂ, w974330 x ↔ ∃ L : PeriodPair, w099071.P.w289135 L = x ∧
    ∃ β : ℂ, β ∉ Set.range (Int.cast : ℤ → ℂ) ∧ ∀ ω ∈ L.lattice, β * ω ∈ L.lattice

def w436525 : Prop := w284355 ∧ w935334 ∧ w446355

def w314734 : Prop := w291593 ∧ w071353 ∧ w684487 ∧ w436525

def w995761 : Prop := w099071.P.w585370 ∧ w099071.P.w153466 ∧ w099071.P.w710860 ∧ w507425 ∧ w314734

theorem w269852 : v785893 (1 : Matrix (Fin 2) (Fin 2) ℤ) := fun d h =>
  isUnit_of_dvd_one (by simpa using h 0 0)

theorem w380561 : v046139 (1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
  simp [v046139]

theorem w424341 (N : ℤ) : (v201174 N).det = N := by
  simp [v201174, Matrix.det_fin_two_of]

theorem w651402 (a b c κ : ℤ) : (w827608 a b c κ).det = κ * (κ + b) + a * c := by
  simp [w827608, Matrix.det_fin_two_of]
  ring

theorem w189679 : (w827608 1 0 1 1).det = 2 := by
  rw [w651402]; norm_num

theorem w589971 : w626052 (w827608 1 0 1 1) Complex.I Complex.I := by
  refine ⟨by rw [w189679]; norm_num, ?_⟩
  simp [w827608]
  ring_nf
  simp [Complex.I_sq]
  ring

end

end w099071.J
