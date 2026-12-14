import P.M86397
import P.M86607
import P.M12420
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p N M : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : w427199 n A} {Z : w295602 n A} {φ : A →+* A}
theorem w389899 {Q : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → ℕ → Prop}
    (h : ∀ p n l (H : w555103 n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → w161820 H μ A) → Q p H μ Λ c) : w453426 (w185926 := (Nat.mul 30 (w399838.Y.v836415 2))) (Sₜ := w399838.Y.w632472.top) Q :=
  fun n l H s => (w056184 s).v817128 fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end w581521.w380013.w559729
