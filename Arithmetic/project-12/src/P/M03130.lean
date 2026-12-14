import P.M19956

noncomputable section
namespace w439130.w208215.w263372
open Classical w439130.w469703 w439130.w057554 w439130.w208215

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def f670928 (i : Fin 4) : F := δ (a i) / a i
def v231836 (i : Fin 4) : F := D (a i) / a i
def w162415 (i j k l : Fin 4) : F :=
  (f670928 δ a i - f670928 δ a j) * (v231836 D a k - v231836 D a l) - (f670928 δ a k - f670928 δ a l) * (v231836 D a i - v231836 D a j)
def m768693 (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![w162415 D δ a 2 3 1 3, w162415 D δ a 2 3 0 3, w162415 D δ a 0 1 1 3, w162415 D δ a 0 2 1 2] i)
def v674267 : F := 4 * (a 0 ^ 8 * f670928 δ a 0 + a 3 ^ 8 * f670928 δ a 3 - a 1 ^ 8 * f670928 δ a 1 - a 2 ^ 8 * f670928 δ a 2)
end defs

end w439130.w208215.w263372
