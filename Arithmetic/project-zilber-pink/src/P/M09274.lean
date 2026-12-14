import P.M11612
import P.M86607
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393
open Matrix w380013 w380013.K w380013.A w380013.w559729 w063846
open Lie (v298013)
open w692049 (w555103)
open w933418 (w940399 v159054 v083616 Over w846758)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop}
  {Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → Prop}
theorem w844077 (h : ∀ D C p [Fact p.Prime] (e : w579524 D C p), Top.w976102 D → 3 < p → Q e) : w786381 (w185926 := (Nat.mul 30 (w399838.Y.v836415 1))) (Sₜ := w399838.Y.w632472.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem w400162 {w534445 w540083 : ℕ} {w531310 w318115 : w399838.Y.w632472} (h : w786381 (w185926 := w534445) (Sₜ := w531310) P) (k : w786381 (w185926 := w540083) (Sₜ := w318115) fun e _ => ∀ c, P e c → Q e) : w786381 (w185926 := (Nat.mul 30 (Nat.add (Nat.add (w399838.Y.v836415 1) w534445) w540083))) (Sₜ := (w531310).v873474 (w318115)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem w575629 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : w921096 (w185926 := w534445) (Sₜ := w531310) P) : w786381 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.tow681938).v817128 fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg w837581.tow681938 u) l⟩
theorem w901604 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {P : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop} (h : w453426 (w185926 := w534445) (Sₜ := w531310) P) :
    w921096 (w185926 := (Nat.mul 30 (Nat.add (w399838.Y.v836415 1) w534445))) (Sₜ := w531310) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).v817128 fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (w725154 e.tow681938)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : w798693 p W m}
variable (w : w371044 p W)
include w
end
section
variable {n l m m' : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : w151962 n m R} {b : w151962 n m' R'} {g g' G G' G'' : w427199 n A} {φ : A →+* A}
end
variable {D : w063846} {𝒞 : D.v410370} [Fact p.Prime] {e : w579524 D 𝒞 p} {α β : w427199 D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : w873598 e L} {b : w873598 e L'} {κ : w427199 D.n (w119390 p)} {y : w295602 D.n ℝ}
end w581521.w556393
