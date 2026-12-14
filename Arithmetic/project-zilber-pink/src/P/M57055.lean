import P.M19977
import P.M86607
import P.M01716
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w926680
open Matrix w380013 w380013.w559729
open w581521.w568236 (w636364 w254398 w660661 w126605 w411717 v011502 w206300 w251474 w862183 w809764)
open w692049 (w555103)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ Λ' : w476069.v574918 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : w151962 n m R} {b : w151962 n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : w427199 n A}
  {Z Z' : w295602 n A}
variable {U V : w798693 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace w613442
variable (K : w613442 p H μ) (ok : a.v364617 p H μ ⊤)
include K ok
variable (el : w760503) (w410163 : w258687) (w : w371044 p W) (w384715 : Lift p σ)
include el w410163 w w384715
end w613442
theorem w230910 (el : w760503) (w410163 : w258687) : w500482 := w581521.w556393.w960202.up ( w300476 fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w w384715 => by
  subst e
  exact ⟨K.w348476 ok el w410163 w w384715, fun _ I => ⟨K.w536752 el w410163 w w384715 I, fun _ _ _ z _ => K.w333256 ok I z⟩⟩)
end w581521.w556393.w926680
