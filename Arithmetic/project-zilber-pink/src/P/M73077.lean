import P.M73150
import P.M86607
import P.M74784
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}
variable {φ : A →+* A} {u : w427199 n A}
theorem w297172 (h : w476069.w271660) (h' : w476069.w259636) (σ : w476069.Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 3) w399838.Y.w943200 fun c => 0 < c ∧ w313887 H c ∧ w925012 H c := by
  obtain ⟨c, c0, κ⟩ := w532599 h σ
  obtain ⟨c', -, a⟩ := h' n l H σ
  refine ⟨c + c', by omega, κ.mono (by omega), fun Λ p F _ _ hp z u g hg => ?_⟩
  have := w220492 F; have := w450627 F
  obtain ⟨h, b, e⟩ := a Λ F (w124499 hp z) p 1 hp.two_le (v014755 (w414567 (by omega) u)) (fun x => (sub_self (x ^ p)).symm ▸ zero_mem _)
    (w835229 (Λ := ⊤)).1 (fun i j o => by rw [not_not.1 fun d => o (one_apply_ne d)]) g hg
  exact ⟨h, b, (mul_one _).symm.trans (e.trans (one_mul _))⟩
end w581521.w556393.w570399
