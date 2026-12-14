import P.M12102
import P.M65890

namespace w595962

open w242173.K Matrix

variable {g c : ℕ}

structure w780547 (Ω : Matrix (Fin g) (Fin g) ℂ) (e : V (Fin g) →ₗ[ℝ] V (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, w443008 Ω (e a) = N *ᵥ w443008 Ω a
  adjoint : ∀ a b, sym (e a) b = sym a (e b)
  idempotent : ∀ a, e (e a) = e a

structure w825309 (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ) (T : V (Fin c) →ₗ[ℝ] V (Fin g)) :
    Prop where
  w499241 : w421579 Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, w443008 Ω (T a) = A *ᵥ w443008 Ω' a
  form : ∀ a b, sym (T a) (T b) = sym a b
  integral : ∀ a l, T a = w502884 l → ∃ l', a = w502884 l'

def w213331 (g : ℕ) : AddSubgroup (V (Fin g)) := (AddMonoidHom.mk' w502884 w561525.w240570).range

def w489908 (Λ : AddSubgroup (V (Fin g))) : AddSubgroup (V (Fin g)) where
  carrier := {b | w101243 Λ b}
  add_mem' := w101243.add
  zero_mem' _ _ := ⟨0, by simp [sym]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [w561525.w985354, e, Int.cast_neg]⟩

def w900959 : Prop := ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (V (Fin g)))
  (S : Set (V (Fin g) → ℂ)), w421579 Ω → Even N → N ≠ 0 → (∀ F ∈ S, w884518 N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, w780547 Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (w100696 g N ^ 2).factorial • (x - e x) = (N : ℝ) • w502884 l

end w595962
