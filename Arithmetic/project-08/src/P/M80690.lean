module
public import P.M69225

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.v349236
open Polynomial NumberField Module w439130.w642147.Frame

def w342514 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), w147410 g ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w707420 w.1 g)).Finite ∧
    (g.natDegree.factorial : ℝ) * w997543 g =
      ∑ v : InfinitePlace F, v.mult * Real.log (w707420 v.1 g) + ∑ᶠ w : FinitePlace F, Real.log (w707420 w.1 g)

def w748709 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 →
  (Function.support fun w : FinitePlace F => Real.log (w x)).Finite ∧
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ᶠ w : FinitePlace F, Real.log (w x) = 0

def w188921 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 1 ≤ n →
  (Function.support fun w : FinitePlace F => Real.log (max 1 (w (n : F)⁻¹))).Finite ∧
    ∑ᶠ w : FinitePlace F, Real.log (max 1 (w (n : F)⁻¹)) = finrank ℚ F * Real.log n

def w013044 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) [Finite ι] (x : ι → F),
  (∀ i, x i ≠ 0) → ∀ q : FinitePlace F → ι, (Function.support fun w : FinitePlace F => Real.log (w (x (q w)))).Finite

end w439130.w642147.Frame.v349236
