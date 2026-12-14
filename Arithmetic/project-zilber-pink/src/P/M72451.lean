module
public import P.M39298

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

def w858548 {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P) (S : h.W.M.Sub κ) : (h.A.res P).M.Sub κ :=
  (h.A.red P (h.e κ S)).map (w264314 h.ω ι κ)

variable {P : Nat.Primes} (ι : 𝓞 L →+* w637941 P)

theorem w336354 (hP : w767388 L P) (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.w858548 ι (S.w530411 S') = (h.w858548 ι S).w530411 (h.w858548 ι S') :=
  h.w099784 P hP ι S S'

theorem w777229 (hP : w767388 L P) (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (h.w858548 ι S).map (t.map ι) ≤ h.w858548 ι (S.map (toF t)) :=
  h.w738573 P hP ι t S

end Ext

end w883580.Field
