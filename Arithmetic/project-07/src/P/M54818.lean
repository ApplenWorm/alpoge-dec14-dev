module
public import P.M35896
public import Mathlib.Analysis.Fourier.AddCircleMulti

@[expose] public section

noncomputable section
namespace w439130.w979832.w552837
open UnitAddTorus MeasureTheory w439130.w979832.w483981

def w289890 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)) : ℂ :=
  ∑ x ∈ w141157 d n, a x * mFourier x t

def w521143 (K : ℝ → ℝ) : Prop := ∀ p : ℝ, 4 ≤ p → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  ∫ t, ‖w289890 4 n a t‖ ^ p ≤
    (625 * K ε) ^ ((p - 4) / 4) * K ε * (n : ℝ) ^ ((p - 4) / 2 + p * ε / 4) * w271733 4 n a ^ (p / 2)

def w136842 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ), ∫ t, ‖w289890 d n a t‖ ^ 4 ≤ w075430 d n a

def w834019 : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ) (t : UnitAddTorus (Fin d)),
  ‖w289890 d n a t‖ ^ 2 ≤ (w141157 d n).card * w271733 d n a

def w328607 : Prop := ∀ n : ℕ, 1 ≤ n →
  ((w141157 4 n).card : ℝ) ^ 4 ≤ 625 * (n : ℝ) ^ 2 * w075430 4 n (fun _ => 1)

def w220665 : Prop := ∀ (p : ℝ), 4 ≤ p → ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  ∫ t, ‖w289890 d n a t‖ ^ p ≤
    ((w141157 d n).card * w271733 d n a) ^ ((p - 4) / 2) * ∫ t, ‖w289890 d n a t‖ ^ (4 : ℝ)

def w823432 : Prop := ∀ K : ℝ → ℝ, w783953 K → ∀ ε > (0 : ℝ), 0 ≤ K ε

def w822739 : Prop := ∀ K : ℝ → ℝ, (∀ ε > (0 : ℝ), 0 ≤ K ε) → w783953 K → w521143 K

end w439130.w979832.w552837
