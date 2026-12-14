import P.M26789
import P.M86607
import P.M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix MvPowerSeries w380013
open Lie (v298013)
def w013629 : Prop := w735131 (w185926 := (w399838.Y.v836415 5)) (Sₜ := w399838.Y.w632472.top) fun {p} e r _ => ∀ m (R R' : Type) [CommRing R] [CommRing R'] (a : w151962 _ m R) (a' : w151962 _ m R') (U V : w798693 p e.W m) N
  (I : w387077 p e.H e.μ e.w836620 (4 * N + 1) a U) (I' : w387077 p e.H e.μ e.w836620 (4 * N + 1) a V) π, ∀ x ∈ v885827 p e.H e.μ e.w836620 N,
  ∀ (y : R' →+* V.S) g G' (f : U.S →+* w413510 1 e.W) (F : V.S →+* r.O), a.v364617 p e.H e.μ ⊤ → a'.v364617 p e.H e.μ ⊤ → a'.w943200 p → I.w209100 I' π →
    v298013 e.H.L g → w925180 e.H e.μ g → (∀ d, w373940 e.H I'.c a' d (RingHom.id _) y (g * x.map V.j)) → w664428 p e.H a' I'.c.φ y G' →
    w697109 I'.c.φ I'.c.G G' (g * x.map V.j) → f.comp U.j = C → F.comp π = r.ι.comp f → w419489 r.ρ (F.comp y) →
    (∀ i, IsAlgebraic r.ι.range (F (y (a'.t i)))) → (∀ i j, IsAlgebraic r.ι.range (F (g i j))) →
      w353565 π (constantCoeff.comp f) (Set.range y ∪ {u | ∃ i j, u = g i j})
end w581521.w556393
