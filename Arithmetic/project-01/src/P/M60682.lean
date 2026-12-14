import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M02552
import P.M04784
import P.M40356
import P.M39144

namespace w892023.w363707

open w217432 w239205 w123946 w242173.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : w870640} [NumberField M] {E : ℚ → w340002} {θ : w811617 n → w340002} {Φ : v419327 M →* AddMonoid.End (w811617 n ⧸ w829584 n)}
  {e₀ : w340002 →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem w953991 (m : w558391 e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := w710058 m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.w456816] at hb
  exact left_ne_zero_of_mul hb

theorem w918580 (m : w558391 e₀ Ω c E θ) (a : Fin 4 → w811617 n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : w529675 n 2, E (w419095 (w837989 b) (∑ j, a j)) * ∏ i, θ (a i + w837989 b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := w819177 m.sg two_ne_zero a
  simp only [m.w456816, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (w953991 m)) this

end w892023.w363707
