module
public import P.M09836

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w075803
open Polynomial NumberField Height Module w439130.w642147.Frame

def w070673 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), w147410 g ≠ 0 →
  w997543 g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (w324515 v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (w324515 w.1 g)

def w862687 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * w324515 w g ∧ (IsNonarchimedean w → w (r - r') ≤ w324515 w g)

def w208737 : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ w997543 g + finrank ℚ L * Real.log 4

def w587510 : Prop := w070673 → w862687 → w208737

def w540624 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def w795615 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def w592138 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def w758557 : Prop := w540624 → w795615 → w592138

def w426938 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], w997543 (g.map (algebraMap F L)) = finrank F L * w997543 g) ∧
    ∀ (f : F[X]) (t : F), w313817 (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * w313817 f t

def w161227 : Prop := w592138 → w426938

end w439130.w642147.Frame.w075803
