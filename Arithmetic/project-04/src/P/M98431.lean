module
public import P.M94702
public import P.M70882
public import P.M91373

@[expose] public section

namespace w387988

theorem w036608 (w296566 : w914032) (w922230 : w915354)
    (w561437 : w799226) (w201916 : w207827) (w788521 : w249816)
    (hTop : w543919) : w830090 :=
  have hL : w860681 := fun p _ t hp ht => by
    obtain ⟨N₀, m₀, c, F, h⟩ := w296566 p t hp ht
    exact w922230 p t N₀ m₀ c F hp ht h
  hTop w788521 (w201916 hL) (w561437 hL).1

def w484985 : Prop :=
  w830090 → w597076 → w613970 → w217311 →
    w739601 → w081749 → w000898

end w387988
