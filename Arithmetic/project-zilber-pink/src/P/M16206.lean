module
public import P.M03944
public import P.M02695

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w493996
variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℚ L} {A : v746865} (w613781 : w493996 L b A) (ω : Module.Basis D ℤ (𝓞 L))
  {κ : Type} [Fintype κ] [DecidableEq κ]
variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w870772 (g : w354531 v642603) (S : w613781.W.M.Sub κ) :
    w613781.w858548 ω ι ((w613781.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (w613781.w858548 ω ι S) := by
  simp only [w493996.w858548]
  rw [w613781.w921794, A.w009409, ((A.res P).act.hom g).w169061]

end w493996

end w883580.Field
