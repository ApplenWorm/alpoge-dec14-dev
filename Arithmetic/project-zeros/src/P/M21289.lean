module

public import P.M45825

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w541013

open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : w541013 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def w795044 (w683382 : κ → ι) (f : κ → w263970 L) (b : ι) : w263970 L :=
  fun τ j => ∑ k ∈ Finset.univ.filter (fun k => w683382 k = b), f k τ j

def w255346 (w683382 : κ → ι) (f : κ → w263970 L) (q' : ℕ) [NeZero q'] (w698149 : ι → w131897 → w778835 E.w.D q') : E.w.W.M.F :=
  w381257 Finset.univ fun b => E.ℛ.w293067 (E.v500975 (w795044 w683382 f b)) q' (w698149 b)

end w920300.w541013

end
