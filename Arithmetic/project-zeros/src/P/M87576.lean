module

public import P.M85473

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L} (F : E.w958371)

def w244122 : E.w.W.M.F := w381257 Finset.univ fun k => E.ℛ.w293067 F.s F.q₁ (F.w220291 k)

def w876644 (j : Fin F.M) : w131897 → w778835 E.w.D F.q := E.w947723 F.X (F.w220291 j)

def w089264 (X₀ : w131897 → w778835 E.w.D F.q) : E.w.W.M.F := E.ℛ.w293067 F.y F.q X₀ ⊞₂ F.w660904

def w252150 (X₀ : w131897 → w778835 E.w.D F.q) : E.w.W.M.F :=
  (E.ℛ.w293067 F.w456816 F.q X₀ ⊞₂ w244122 F) ⊞₂ E.ℛ.w293067 F.c F.q X₀



end w920300.w541013.w415458

end
