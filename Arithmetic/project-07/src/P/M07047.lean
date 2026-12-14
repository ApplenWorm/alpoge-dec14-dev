import P.M43777
import P.M19073
import P.M60024

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E
open w357961 w357961.w075803

abbrev v936915 := w131897 → ℤ
variable {σ τ : Type} [Fintype σ] [Fintype τ]

def v008408 (Z : σ → v936915) : Measure (σ → ℤ) := w682678.map fun ω α => Z α ω
def w931289 (Z : σ → v936915) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ w514042 (v008408 Z) (Measure.pi fun α => w631431 (z α)) ≤ π
def v686540 (X : v936915) (x π : ℝ) : Prop := Loc X ∧ w514042 (w682678.map X) (w631431 x) ≤ π
def w932892 (Z Z' : σ → v936915) (π : ℝ) : Prop := v780494 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π
def v949032 (Z : σ → v936915) (Q : σ → ℕ) (π : ℝ) : Prop :=
  w514042 (w682678.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => w842384 (Q α : ℤ)) ≤ π
def w060389 (g : w354531) (Z : σ → v936915) : σ → v936915 := fun α => w205776 g (Z α)
def w519805 [DecidableEq σ] (Z : σ → v936915) (α γ : σ) (β χ : ℤ) : σ → v936915 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω
def w153885 (V : τ → v936915) (w : τ → ℝ) (I' : Finset v642603) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set v642603)) ∧ v008408 V = Measure.pi fun β => w631431 (w β)
def w422576 (x y : ℝ) (u : ℕ) : ℝ := 2 * (Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 / Real.exp x
def w395727 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → v936915) (E : σ → w131897 → ZMod q) (p : ℝ) : Prop :=
  w369767 (fun ω α => E α ω) ∧ v780494 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end w439130.E
