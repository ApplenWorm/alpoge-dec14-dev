import Mathlib
set_option autoImplicit false

namespace w249175.P.w665443
variable {Q : Type} [Field Q] [IsAlgClosed Q] [CharZero Q] (e : Q →+* ℂ)

theorem lift {a : ℂ} (h : IsAlgebraic ℚ a) : ∃ x, e x = a := by
  let _ := e.toAlgebra
  have : IsScalarTower ℚ Q ℂ := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  exact minpoly.mem_range_of_degree_eq_one Q a (IsAlgClosed.degree_eq_one_of_irreducible Q (minpoly.irreducible (h.tower_top Q).isIntegral))

theorem w721285 {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) : ∃ j : L →+* Q, ∀ x, e (j x) = i x := by
  choose f hf using fun x : L => lift e ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom i.toRatAlgHom)
  have hf : ∀ x, e (f x) = i x := hf
  exact ⟨{ toFun := f
           map_one' := e.injective (by simp [hf])
           map_mul' := fun x y => e.injective (by simp [hf])
           map_zero' := e.injective (by simp [hf])
           map_add' := fun x y => e.injective (by simp [hf]) }, hf⟩

theorem v485831 {a : ℂ} {n : ℕ} (hn : 0 < n) (h : a ^ n = 1) : ∃ ζ, IsOfFinOrder ζ ∧ e ζ = a := by
  obtain ⟨ζ, rfl⟩ := lift e (IsAlgebraic.of_pow hn (h ▸ isAlgebraic_one) : IsAlgebraic ℚ a)
  exact ⟨ζ, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e.injective (by rw [map_pow, h, map_one])⟩, rfl⟩

omit [IsAlgClosed Q] [CharZero Q] in
theorem v477196 {κ : Type} {y z : κ → Q} {t c : ℂ} (t0 : t ≠ 0) (h : ∀ b, t * e (y b) = c * e (z b)) : y = 0 ∨ ∃ u : Q, u ≠ 0 ∧ y = u • z := by
  by_cases w253539 : y = 0
  · exact .inl w253539
  obtain ⟨b, hb⟩ := Function.ne_iff.1 w253539
  have hb : y b ≠ 0 := hb
  have h1 := mul_ne_zero_iff.1 ((h b).symm.trans_ne (mul_ne_zero t0 ((map_ne_zero e).2 hb)))
  refine .inr ⟨y b / z b, div_ne_zero hb ((map_ne_zero e).1 h1.2), funext fun b' => e.injective (mul_left_cancel₀ t0 ?_)⟩
  rw [h, Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, ← mul_assoc, ← mul_div_assoc, h, mul_div_cancel_right₀ _ h1.2]

end w249175.P.w665443
