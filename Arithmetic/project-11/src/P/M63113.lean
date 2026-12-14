import P.M43777
import P.M19073
import P.M60024
import Mathlib.MeasureTheory.Constructions.Pi

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803

abbrev w226370 := w131897 → ℤ

variable {σ τ : Type} [Fintype σ] [Fintype τ]

def w237030 (Z : σ → w226370) : Measure (σ → ℤ) := w682678.map fun ω α => Z α ω

def w265253 (Z : σ → w226370) (z : σ → ℝ) (π : ℝ) : Prop :=
  (∀ α, Loc (Z α)) ∧ w514042 (w237030 Z) (Measure.pi fun α => w631431 (z α)) ≤ π

def w301791 (X : w226370) (x π : ℝ) : Prop := Loc X ∧ w514042 (w682678.map X) (w631431 x) ≤ π

def w587580 (Z Z' : σ → w226370) (π : ℝ) : Prop :=
  v780494 (fun ω => ∃ α, Z α ω ≠ Z' α ω) ≤ π

def w225284 (Z : σ → w226370) (Q : σ → ℕ) (π : ℝ) : Prop :=
  w514042 (w682678.map fun ω α => Z α ω % (Q α : ℤ)) (Measure.pi fun α => w842384 (Q α : ℤ)) ≤ π

def w982874 (g : w354531) (Z : σ → w226370) : σ → w226370 := fun α => w205776 g (Z α)

def w626543 [DecidableEq σ] (Z : σ → w226370) (α γ : σ) (β χ : ℤ) : σ → w226370 :=
  Function.update Z α fun ω => β * Z α ω + χ * Z γ ω

def w839858 (V : τ → w226370) (w : τ → ℝ) (I' : Finset v642603) : Prop :=
  (∀ β, DependsOn (V β) (I' : Set v642603)) ∧ w237030 V = Measure.pi fun β => w631431 (w β)

def w239044 [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → w226370) (E : σ → w131897 → ZMod q) (p : ℝ) :
    Prop :=
  w369767 (fun ω α => E α ω) ∧ v780494 (fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q)) ≤ p

end w403962
