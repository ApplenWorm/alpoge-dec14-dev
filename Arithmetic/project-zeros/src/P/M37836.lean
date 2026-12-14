module

public import P.M20465

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w262893.w202097
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

def w603824 (F : E.w168529) (i : ℕ) : E.w.W.M.F :=
  if h : i < F.S.r then E.ℛ.w293067 (F.e i) F.S.w245590 (fun ω => F.X.U ω ⟨i, h⟩) else 0

def w344057 (F : E.w168529) (j : ℕ) : E.w.W.M.F :=
  w381257 (Finset.range (F.S.r - j)) fun i => w603824 F (i + j)

def wt (F : E.w168529) (j : ℕ) : E.w.W.M.F := w344057 F (j + 1) ⊞₂ (E.A)⁻¹ • F.w653813

end w920300.w541013.w262893.w202097

end
