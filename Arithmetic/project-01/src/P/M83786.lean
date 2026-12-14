import P.M08415

noncomputable section
namespace w439130.w906888.w731238.w853034
open w357961.w560388.w846893 MvPolynomial

namespace w173192

theorem w899177 (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (i : ℕ) (n : ℤ) :
    w474281 p i ((n : WittVector p S)) = (n : WittVector p S) :=
  Function.iterate_fixed (map_intCast (WittVector.frobenius (p := p) (R := S)) n) i

end w173192

theorem w590970 : w173192 := by
  intro p _ ι _ _ dep c K _ z
  unfold v908241 w888348
  refine Finset.prod_congr rfl fun β _ => ?_
  simp only [w664217, w173192.w899177, map_intCast]

end w439130.w906888.w731238.w853034
