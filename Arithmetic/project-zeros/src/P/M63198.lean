module
public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

structure w163219 (η : ℝ) (e : ℝ → ℝ) : Prop where
  supp : ∀ x, e x ≠ 0 → x ∈ Set.Ioo (1 - η / 4) (1 + η / 2)
  nonneg : ∀ x, 0 ≤ e x
  w402674 : ∀ x, e x ≤ 1 / 2
  w994276 : ∀ x y, |e x - e y| ≤ (2 / η + 1) * |x - y|
  low : ∀ x ∈ Set.Icc (1 - η / 8) (1 + η / 8), 1 / 8 ≤ e x

def w596920 (e : ℝ → ℝ) (h : ℝ) (r : ℤ) : ℝ := e (Real.exp (r * h))

def w108474 (η h : ℝ) : ℕ := ⌈η / h⌉₊

def w866209 (e : ℝ → ℝ) (η h : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc (-(w108474 η h : ℤ)) (w108474 η h), w596920 e h r

def w879150 (e : ℝ → ℝ) (η h : ℝ) (j₁ j₂ t : ℤ) : ℝ :=
  (∑ j ∈ Finset.Ico j₁ j₂, w596920 e h (t - j)) / w866209 e η h

def w725566 (e : ℝ → ℝ) (η h β : ℝ) (j₁ j₂ : ℤ) (μ : ℝ) : ℝ :=
  if 0 < μ then w879150 e η h j₁ j₂ ⌊Real.log (μ / β) / h⌋ else 0

def w578153 (η x : ℝ) : ℝ := max 0 (min (1 + η / 2 - x) (2 * x - 2 + η / 2)) / η

end w883580
