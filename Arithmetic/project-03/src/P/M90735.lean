module
public import P.M81064
public import P.M26075

@[expose] public section

noncomputable section
namespace w387988.w898504.w363232
open Finset Module w351061
open scoped Pointwise Classical

def w227842 (N₀ : ℕ → ℕ → ℕ) : Prop := ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (A B C : Finset F) (N : ℕ), A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
    #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨ (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

def w496674 (c : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
  finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
    (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(w903181 h A) : ℝ) (#(v347419 h A) : ℝ)

def w159041 : Prop := w227842 fun d n => w719260 9 (10 ^ 9 * (n + 1) ^ 2 + d)

def w906684 : Prop := w496674 fun h d n => w719260 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

end w387988.w898504.w363232
