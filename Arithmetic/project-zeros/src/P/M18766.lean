module
public import P.M48227
public import P.M76271
public import P.M26886
public import P.M87874

@[expose] public section

noncomputable section
namespace w883580.Field
open w357961 w903466 w904492

namespace w507421
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : v640539 𝔽 O M P 𝔓} {ι : O →+* w637941 P} {R : w322504.{0} (w637941 P)}
  (Z : w507421 B ι R)

theorem w426737 (c : w569116 M) {p : w637941 P × w637941 P} (hp : p ≠ 0) {p' : 𝔽 × 𝔽} (hp' : p' ≠ 0) :
    (Z.w520393 c p).v008408 = (c.v892529 p').v008408 := by
  refine w560912.w587381 (l := (⊤ : Filter Unit)) tendsto_const_nhds tendsto_const_nhds fun _ a => ?_
  show val (((Z.w369857 c).w663251 p).w392085.step a) = val ((c.w663251 p').w392085.step a)
  rw [w023178.w120855, w023178.w120855, w322504.w230914, w322504.w230914, w657597.w453610 _ hp, w657597.w453610 _ hp']
  exact (Z.w516638 (c.deg a)).2.1

end w507421

end w883580.Field
