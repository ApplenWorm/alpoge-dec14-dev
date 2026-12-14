import P.M25740
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing
open w933418 (w940399 v159054 v083616 w289150 Over w605271)
open w692049 (w277309)
abbrev w386815 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (P : w218171) : Prop := w786381 (w185926 := w185926) (Sₜ := Sₜ) fun e _ => P e
theorem w386815.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {P} (w689790 : w386815 (w185926 := w405377) (Sₜ := w622147) P) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w386815 (w185926 := w185926) (Sₜ := Sₜ) P := w581521.w380013.w786381.up w689790
theorem w386815.v873474 {w534445 w540083 : ℕ} {w531310 w318115 : w399838.Y.w632472} {P Q : w218171} (a : w386815 (w185926 := w534445) (Sₜ := w531310) P) (b : w386815 (w185926 := w540083) (Sₜ := w318115) Q) : w386815 (w185926 := (Nat.mul 30 (Nat.add (Nat.add (w399838.Y.v836415 1) w534445) w540083))) (Sₜ := (w531310).v873474 (w318115)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem w386815.mono {w534445 : ℕ} {w531310 : w399838.Y.w632472} {P Q : w218171} (a : w386815 (w185926 := w534445) (Sₜ := w531310) P) (h : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p), P e → Q e) : w386815 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem w749474 : w386815 (w185926 := (w399838.Y.v836415 1)) (Sₜ := w399838.Y.w632472.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : w427199 D.n ℚ} {y y' : w295602 D.n ℝ} {γ : w473129 D.n}
variable [Fact p.Prime] {e : w579524 D 𝒞 p} {a : w289150 e.w 𝒞 e.s L} {b : w289150 e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : w387038 e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : w300491 e}
variable (h3 : 3 < p)
include h3
end w581521.w380013.X
