import P.M58596
import P.M32929

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w234091
open Matrix Module w581521.L

theorem w207706 : w931733 := fun A _ B ρ s p i h => by
  have nn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases e : x = 0
    · simp [e]
    · exact (p x e).le
  have k : ∀ (n : ℕ) x, B x x < n → ρ x = x := fun n => by
    induction n with
    | zero => exact fun x a => absurd (nn x) (by simpa using a)
    | succ n ih =>
      intro x a
      obtain ⟨y, e⟩ := h x
      by_cases z : y = 0
      · rwa [z, smul_zero, sub_eq_zero] at e
      have e1 := congrArg (fun t => B t t) e
      have e2 := nn (ρ x + x)
      have w694113 := congrArg (fun t => B t y) e
      have w033666 := i x x
      have w574061 := p y z
      have w727708 := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 w694113 a
      have w586233 := i x y
      rw [ih y (by omega)] at w586233
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end w581521.w234091
