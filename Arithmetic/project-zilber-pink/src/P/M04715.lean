module
public import P.M67883
public import P.M47615

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field.v690086.w993584.w039709
open w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w472434 (p : v921748 L) : 1 ≤ w852458 p := by
  haveI : (RingHom.ker p.1.ι).IsPrime := RingHom.ker_isPrime _
  exact (w452650 (RingHom.ker p.1.ι) (w575112 p.1.ι)).1

end w883580.Field.v690086.w993584.w039709
