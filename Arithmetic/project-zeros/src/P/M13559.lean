module

public import P.M83083

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

def w321216 (F : E.w168529) : E.w.W.M.F :=
  w381257 Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • w851296 E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)

def w883766 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) : E.w.W.M.F :=
  (w381257 Finset.univ fun j : Fin F.S.r => (F.σ 0 - F.σ j).toNNReal • w851296 E.w.W (F.X.H j)) ⊞₂
    (F.σ 0).toNNReal • w851296 E.w.W C

def w125063 (F : E.w168529) : E.w.W.M.F := F.w391006 ⊞₂ (F.σ 0).toNNReal • w851296 E.w.W F.X.A

end w920300.w541013.w928397

end
