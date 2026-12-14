import P.M70687
import P.M86607
import P.M22567
import P.M79009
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
variable {n l p c : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' : w427199 n A}
theorem w532599 (h : w476069.w271660) (σ : w476069.Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => 0 < c ∧ w313887 H c := by
  obtain ⟨c, c0, hc⟩ := h n l H σ
  obtain ⟨𝒟, -, hD⟩ := hc ⊤
  obtain ⟨c', -, w858857⟩ := σ.w226299
  refine ⟨c + c', by omega, w858857 _ (by omega), fun R _ _ u g a F _ f hf => ?_⟩
  have γ := (w858857 _ (by omega) R u).1
  have v : IsUnit (c.factorial : R) := w414567 (by omega) u
  obtain ⟨δ, ⟨d, k, hk, e⟩, -⟩ := (hD R (v014755 v) g).1 a
  obtain ⟨δ₁, ⟨d₁, k₁, hk₁, e₁⟩, -⟩ := (hD R (v014755 v) 1).1 (w835229 (Λ := ⊤)).1
  rw [w476069.w749008 γ.two] at hk hk₁
  have t : ∀ {δ : w427199 n ℤ} {g k : w427199 n R}, (c.factorial : R) • g = δ.map Int.cast * k →
      (c.factorial : F) • g.map f = δ.map Int.cast * k.map f := fun e => Matrix.ext fun i j => by
    simpa [mul_apply] using congrArg f (congrFun₂ e i j)
  obtain rfl : δ = δ₁ := ((hD F (v014755 (w569781 v f)) _).1 (w468587 a f)).unique
    ⟨d, _, w476069.w749008 (γ.map f).two ▸ w476069.w558780 f γ.two hk, t e⟩
    ⟨d₁, _, w476069.w749008 (γ.map f).two ▸ mul_mem (w476069.w558780 f γ.two hk₁) hf, by
      rw [RingHom.mapMatrix_apply, ← Matrix.mul_assoc, ← t e₁, Matrix.map_one _ (map_zero f) (map_one f), smul_mul_assoc, one_mul]⟩
  obtain ⟨k', hk', e', -⟩ := γ.tow161820.w086024 hk₁
  have : g = k' * k := w766342 v.isRegular (by
    rw [e, ← one_mul (k' * k), ← smul_mul_assoc, e₁, mul_assoc, ← mul_assoc k₁, e', one_mul])
  exact this ▸ mul_mem hk' hk
theorem w958768 (h : w476069.w271660) : w204675 := fun _ _ _ σ => let (.intro (b := _) c ⟨c0, κ⟩) := w532599 h σ
  ⟨c, c0, fun _ _ _ hp hc _ _ _ _ _ j a _ _ f hf =>
    ⟨a, fun _ _ f' => (κ.v202846 (w858303 hp hc j) a f').2 ((κ.v202846 (w858303 hp hc j) a f).1 hf)⟩⟩
end w581521.w556393.w570399
