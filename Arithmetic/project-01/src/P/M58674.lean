import Mathlib
import P.M10184
import P.M75648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w160848.K

noncomputable section

def w124289 (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))
def w915658 (u : ℝ) : ℝ := (u + Real.sqrt (u ^ 2 + 4)) / 2
def w407476 (t u : ℝ) : ℂ := w124289 t + (3 / 4 + w915658 u) * Complex.I
def w391663 {ι ν : Type} (e₁ e₂ : ν → ι) (x : ι → ℝ) (n : ν) : ℂ := w407476 (x (e₁ n)) (x (e₂ n))

def w314734 : Prop :=
  (∃ K : w920401.w263970 8, ∀ (ι ν : Type) [Fintype ι] [DecidableEq ι] [Fintype ν] (e₁ e₂ : ν → ι) (S : ℕ),
    Function.Injective (Sum.elim e₁ e₂) → 16 ≤ S → Fintype.card ι ≤ S →
      ∃ L : List (w920401.w523590 ι), K.ok S L ∧ ∀ n,
        (fun x => (w391663 e₁ e₂ x n).re) ∈ w920401.W L ∧ (fun x => (w391663 e₁ e₂ x n).im) ∈ w920401.W L ∧
        (fun x => (w099071.w478872 (w391663 e₁ e₂ x n)).re) ∈ w920401.W L ^ 4 ∧
        (fun x => (w099071.w478872 (w391663 e₁ e₂ x n)).im) ∈ w920401.W L ^ 4) ∧
  Continuous (fun p : ℝ × ℝ => w407476 p.1 p.2) ∧ Function.Injective (fun p : ℝ × ℝ => w407476 p.1 p.2) ∧
  Set.range (fun p : ℝ × ℝ => w407476 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im}

end

end w160848.K
