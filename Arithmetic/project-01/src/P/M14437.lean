import Mathlib
set_option autoImplicit false

namespace w249175.P.w789025
theorem w905775 (x y : Fin 4) : ∃ z : ℤ, (((x + y : Fin 4) : ℕ) : ℚ) / (4 : ℕ) - (((x : ℕ) : ℚ) / (4 : ℕ) + ((y : ℕ) : ℚ) / (4 : ℕ)) = z := by
  refine ⟨-((x.1 + y.1) / 4 : ℕ), ?_⟩
  have : ((4 * ((x.1 + y.1) / 4) + (x + y).1 : ℕ) : ℚ) = (x.1 + y.1 : ℕ) := congrArg _ (Nat.div_add_mod _ 4)
  rw [Int.cast_neg, Int.cast_natCast]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at this
  field_simp
  linarith
theorem w151132 {G k : Type} [AddCommGroup G] [Fintype G] [Field k] {χ : G → k} (h : ∀ a b, χ (a + b) = χ a * χ b) {b : G} (n : χ b ≠ 1) :
    ∑ a, χ a = 0 := by
  have := Equiv.sum_comp (Equiv.addLeft b) χ
  simp only [Equiv.coe_addLeft, h, ← Finset.mul_sum] at this
  exact eq_zero_of_mul_eq_self_left n this
theorem w755921 {k : Type} [Field k] [CharZero k] {e : ℚ → k} (h : ∀ s t, e (s + t) = e s * e t) (o : e 1 = -1) {x : Fin 4} (n : x ≠ 0) :
    e ((x : ℕ) / 2) ≠ 1 := fun z => by
  have a := h ((x : ℕ) / 2) ((x : ℕ) / 2)
  have b := h (1 + 1) 1
  rw [h 1 1, o] at b
  rw [z, add_halves] at a
  obtain ⟨_ | _ | _ | _ | x, l⟩ := x
  · exact n rfl
  · norm_num [o] at a
  · norm_num [o] at z
  · norm_num at a b
    norm_num [b] at a
  · omega
theorem fin {X : Type} {f : ℕ → X} {N : ℕ} (n : N ≠ 0) (h : ∀ m, f (m + N) = f m) : (Set.range f).Finite :=
  ((Set.finite_lt_nat N).image f).subset (by
    rintro _ ⟨m, rfl⟩
    exact ⟨_, Nat.mod_lt m (Nat.pos_of_ne_zero n), Function.Periodic.map_mod_nat h m⟩)
theorem v811181 (h : ℕ) : Fintype.card ((Fin h → Fin 4) × (Fin h → Fin 4)) ≤ 16 ^ h := by simp [← mul_pow]
theorem v580090 {n : Type} [Fintype n] [DecidableEq n] (u v : n → ℚ) (x : n) {f : (n → Fin 4) → n → ℚ} (h : ∀ c i, f c i = ((c i : ℕ) : ℚ) / (4 : ℕ)) :
    2 * (u ⬝ᵥ 4 • f (Pi.single x 1) - v ⬝ᵥ 4 • f 0) = 2 * u x ∧ 2 * (u ⬝ᵥ 4 • f 0 - v ⬝ᵥ 4 • f (Pi.single x 1)) = -(2 * v x) := by
  have a : 4 • f (Pi.single x 1) = Pi.single x 1 := funext fun y => by by_cases e : y = x <;> simp [h, e]
  have b : f 0 = 0 := funext fun y => by simp [h]
  rw [a, b]
  simp
theorem w020806 (x : ℕ) : 2 * ((x : ℚ) / (4 : ℕ)) = x / 2 := by push_cast; ring
end w249175.P.w789025
