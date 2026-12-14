import P.M29731
import P.M53412
import P.M08990

set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open w380013

instance : E.v742983 := ⟨w726954.w277219⟩
theorem v602622 : w760503 := fun _ _ _ _ _ _ _ _ _ c h _ a m => E.v602622 c h a m
theorem ex : w870515 := fun _ _ _ _ _ => E.ex
theorem w910061 : w748115 := fun _ _ _ _ _ _ _ _ _ => E.w910061
theorem v874003 : w015664 := fun _ _ _ _ => E.v874003
def w798693.w628036 {p m : ℕ} {W V : Type} [CommRing W] [CommRing V] (U : w798693 p W m) (π : U.S →+* V) (c : w590302 p V) (h : w377851 p π) : w798693 p W m where
  S := V
  j := π.comp U.j
  t i := π (U.t i)
  pad := c
  w368920 := MvPolynomial.comp_eval₂Hom U.j U.t π ▸ E.w862183.comp U.w368920 h
theorem w745275 : w842124 := fun _ _ _ _ U w => ⟨E.w165537 w U.pad U.w368920, E.w570589 w U.w368920, fun _ => E.v749107 w U.pad U.w368920,
  fun f d => E.w807418 w U.pad U.w368920 f fun z a => d z a trivial,
  fun h => let ⟨_, _, π, a, b, c⟩ := E.v807956 U.pad.1 h; ⟨U.w628036 π a b, π, ⟨rfl, fun _ => rfl⟩, c⟩, E.w797147 w U.pad U.w368920⟩

end w581521.w556393
