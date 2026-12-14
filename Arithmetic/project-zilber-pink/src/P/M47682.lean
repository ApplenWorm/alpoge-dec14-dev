module
public import P.M16206
public import P.M70239
public import P.M74832
public import P.M19475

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

theorem w248425 (hb : ∀ j, b j = (ω j : L)) (P : Nat.Primes) (ι : 𝓞 L →+* w637941 P) :
    (∀ (g : w354531 v642603) {κ : Type} [Fintype κ] [DecidableEq κ] (S : w613781.W.M.Sub κ),
      w613781.w858548 ω ι ((w613781.W.act.hom g).app κ S) = ((A.res P).act.hom g).app κ (w613781.w858548 ω ι S)) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (S : w613781.W.M.Sub κ)
      (S' : w613781.W.M.Sub κ'), w613781.w858548 ω ι (S.w530411 S') = (w613781.w858548 ω ι S).w530411 (w613781.w858548 ω ι S')) ∧
    (∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ'] (t : Matrix κ' κ (𝓞 L))
      (S : w613781.W.M.Sub κ), (w613781.w858548 ω ι S).map (t.map ι) ≤ w613781.w858548 ω ι (S.map (toF t))) ∧
    ∀ U : A.M.Sub Unit, w613781.w858548 ω ι (w613781.ext Unit U) = A.red P U := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g κ _ _ S
    exact w613781.w870772 ω ι g S
  · intro κ κ' _ _ _ _ S S'
    exact w613781.w996730 ω ι hb S S'
  · intro κ κ' _ _ _ _ t S
    exact w613781.w913954 ω ι hb t S
  · intro U
    exact w613781.w691212 ω ι U

end w493996

end w883580.Field
