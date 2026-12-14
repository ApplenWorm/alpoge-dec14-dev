import Mathlib

open scoped ENNReal BigOperators
noncomputable section
namespace w439130.w286904

def v739766 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, ((j : ℕ) + 1) * p ^ ((j : ℕ) + 1) * α j
def v645221 (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ ((j : ℕ) + 1) * α j
def v455516 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-1 / (T * p ^ m)))
def v333875 (p m : ℕ) (T : ℝ) : ℝ≥0∞ := ∑' α : Fin m → ℕ, v455516 p m T ^ v739766 p α
def w562433 (m D i : ℕ) (T : ℝ) : ℝ := m * Real.exp (-D / T) * (-T * Real.log (1 - Real.exp (-i / T)) + T / i)
def w111917 (q m D i N : ℕ) (T : ℝ) : Prop :=
  q * (D + i : ℝ) + q * w562433 m D i T ≤ N + (q - 2 : ℝ) * (T * (harmonic m : ℝ) - 2)

def w930770 : Prop := ∀ (p m : ℕ) (T : ℝ), 2 ≤ p → 0 < T → v333875 p m T ≠ 0 ∧ v333875 p m T ≠ ⊤ ∧ ∃ μ : ℝ, 0 ≤ μ ∧
  p ^ m * (T * (harmonic m : ℝ) - 2) ≤ μ ∧
  ∑' α : Fin m → ℕ, (v645221 p α : ℝ≥0∞) * v455516 p m T ^ v739766 p α = ENNReal.ofReal μ * v333875 p m T

def w888298 : Prop := ∀ (p m g : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m →
  ∑' α : Fin m → ℕ, (if g < v645221 p α then v455516 p m T ^ v739766 p α else 0) ≤ m * v455516 p m T ^ g * v333875 p m T

def w478426 : Prop := ∀ (p m D i : ℕ) (T : ℝ), 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i →
  ∑' x : ℕ × ℕ × (Fin m → ℕ),
      (if D * p ^ m + (x.1 + 1) * (i * p ^ m + x.2.1) < v645221 p x.2.2 then v455516 p m T ^ v739766 p x.2.2 else 0) ≤
    ENNReal.ofReal (p ^ m * w562433 m D i T) * v333875 p m T

abbrev w937576 (p m N : ℕ) : Type :=
  {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + v645221 p x.2.1 + v645221 p x.2.2 ≤ N * p ^ m}
abbrev w135607 (p m D i : ℕ) : Type := {x : ℕ × (Fin m → ℕ) × (Fin m → ℕ) // x.1 + v645221 p x.2.1 < (D + i) * p ^ m}
abbrev w875754 (p m D i : ℕ) : Type :=
  {x : (ℕ × ℕ) × (Fin m → ℕ) × (Fin m → ℕ) // D * p ^ m + (x.1.1 + 2) * (i * p ^ m + x.1.2) < v645221 p x.2.1}

def w430389 : Prop := ∀ (q p m D i N : ℕ) (T : ℝ), 2 ≤ q → 2 ≤ p → 0 < T → 1 ≤ m → 1 ≤ i → w111917 q m D i N T →
  q * (∑' x : w135607 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2) +
      ∑' x : w875754 p m D i, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2)) <
    ∑' x : w937576 p m N, v455516 p m T ^ (v739766 p x.1.2.1 + v739766 p x.1.2.2)

def w576128 : Prop := ∀ h t : ℕ, 5 ≤ t →
  w111917 3 (2 ^ h) (4 * t * (h + 3)) t (8 * t * (h + 3) + 17 * t) (4 * t / Real.log 2)

def w305050 : Prop := w888298 → w478426
def w251090 : Prop := w930770 → w478426 → w430389

end w439130.w286904
