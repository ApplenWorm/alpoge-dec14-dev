module

public import P.M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w346616
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

def w392675 (F : E.w168529) (k : ℕ) : E.w.W.M.F :=
  E.w158919 (fun j : Fin F.S.r => F.e j) (fun j => F.S.N j)
    (fun j => if (j : ℕ) < k then F.X.X' j else F.X.X j)

theorem w575187 (F : E.w168529) : F.u = E.A • w392675 F F.r := by
  have h : ∀ j : Fin F.S.r, (j : ℕ) < F.r := fun j => F.r_eq ▸ j.isLt
  simp only [w168529.u, w392675, h, ite_true]

end w920300.w541013.w346616

end
