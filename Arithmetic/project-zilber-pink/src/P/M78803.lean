import P.M45598
import P.M86607
import P.M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846
open w692049 (w793557 w555103)
open Lie (v298013)
section
variable (p : ℕ) {n l m : ℕ} (H : w555103 n l) (μ : Fin l → ℤ) (Λ : w476069.v574918 l) {A R : Type} [CommRing A] [CommRing R]
variable (a : w151962 n m R)
end
def w453426 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop) : Prop :=
  w476069.w461842 (w185926 := w185926) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem w453426.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w453426 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w453426 (w185926 := w185926) (Sₜ := Sₜ) Q := w581521.w476069.w461842.up w689790
section
variable {p : ℕ} (e : Loc p)
end
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p)
variable {e}
variable (e)
def w786381 (w185926 : ℕ) (Sₜ : w399838.Y.w632472) (Q : ∀ {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime], w579524 D C p → ℕ → Prop) : Prop :=
  ∀ (D : w063846) (C : D.v410370) (g : w837581 D C), Top.w976102 D → w399838.Y.w213904 ((w399838.Y.w943200 D).v873474 ((w399838.Y.w943200 C).v873474 ((w399838.Y.w943200 g).v873474 (Sₜ)))) w185926 w399838.Y.w943200 fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : w579524 D C p), e.tow837581 = g → c < p → Q e c
theorem w786381.up {w405377 w185926 w324884 : ℕ} {Sₜ w622147 : w399838.Y.w632472} {Q} (w689790 : w786381 (w185926 := w405377) (Sₜ := w622147) Q) [w602661 : w399838.Y.w488775 Sₜ w622147 w324884]
    [w399838.Y.Le (Nat.add w405377 w324884) w185926] : w786381 (w185926 := w185926) (Sₜ := Sₜ) Q := @fun x0 x1 w838305 w862646 => (@w689790 x0 x1 w838305 w862646).lift w602661
def w072480 : Prop := w786381 (w185926 := (w399838.Y.v836415 35)) (Sₜ := w399838.Y.w632472.top) fun e c => ∃ Y, w702952 e c Y
end w581521.w380013
