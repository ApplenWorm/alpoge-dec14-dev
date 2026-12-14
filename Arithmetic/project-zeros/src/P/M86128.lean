import P.M18124
import P.M92361
import P.M13249

namespace w920300.v527048

theorem w741371 (h : w883580.Field.v690086.w568843) (hq : w850815) :
    ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L],
      Nonempty (v478720 (w883580.w761053 L)) → w285283 (w883580.w761053 L) :=
  fun L _ _ _ hD => w493943 L (w883580.Field.v690086.w991270 h L) hq hD

theorem w750324 (h : w883580.Field.v690086.w568843) (hq : w850815) : w165825 :=
  w920300.Classical.w068442 (w883580.Field.v690086.w442776 h) (w741371 h hq)

theorem w640480 (h : w883580.Field.v690086.w568843) (hq : w850815) : w934547 :=
  w920300.Classical.w682740 (w883580.Field.v690086.w442776 h) (w741371 h hq)

theorem w562178 (h : w883580.Field.v690086.w568843) (hq : w850815) : w305450 :=
  w920300.Classical.w073332 (w883580.Field.v690086.w442776 h) (w741371 h hq)

end w920300.v527048
