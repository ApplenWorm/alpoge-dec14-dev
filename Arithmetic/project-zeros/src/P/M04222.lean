module
public import P.M47836
public import P.M97387

@[expose] public section

noncomputable section

namespace w920300.w196431

open w357961 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w203095 (h : Ext L) : w237249 h.W := h.dense

def w590413 (h : Ext L) : w920300.v916385 h where
  φ := w857936 (w203095 h)
  spec := w905444 (w203095 h)

end w920300.w196431
