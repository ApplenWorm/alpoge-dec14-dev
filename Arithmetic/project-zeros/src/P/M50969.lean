module

public import P.M68732
public import P.M67664

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w493791
open w883580 w357961 w357961.w080701 w903466 w920300

variable {w : w178017}

theorem w744235 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (y : w889322 w Δ) (C : w131897 → Γ) (Z : w131897 → Δ)
    (w858106 : w369767 (v908891 C Z)) (ρ : ℝ≥0) :
    w831599 Z (y.Y Z ⊞₂ ρ • w851296 w.A.tow058570 C) = y.Y Z := by
  obtain ⟨hC, w512847, w108149⟩ := w250976.1 w858106
  exact v476208.v542217.w512242 w.A w512847.1 hC.1 w108149.symm (y.mean Z w512847) (y.fix Z w512847) ρ

end w920300.w493791
