import P.M13008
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
variable {s : ℤ} {c : A} {u : w427199 n A} {ν : Fin l → ℤ}
theorem w016392 : w726845 := w581521.w556393.w960202.up ( w300476 fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w w384715 _ I _ _ _ _ _ P w952638 f =>
  ⟨K.w062938 I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.w361331 I.ok.1 P I.ok.2.2 f q w.2.1 (w782877 (mem_span_singleton_self _) (w972394 w) (w411717 w952638 w384715)) h).2⟩)
end w581521.w556393.w926680
