import P.M50874

noncomputable section

open MvPolynomial w439130.V.w052580 w439130.w733592

namespace w439130.w843849.w853740

scoped instance (priority := high) w058709 : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def w347568 : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem w986713 : w347568 ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [w347568] using h

def v532100 : v827334 ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  w501751 := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def w013820 : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem w500697 : aeval v532100.x w013820 = w347568 := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def w956611 : w546665 v532100 where
  count := 1
  size := 1
  eqn _ _ := w013820
  deg _ := 6
  level := 2
  weight _ := 1
  w124439 := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [w500697]; exact w986713⟩

def v929462 : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / w347568

end w439130.w843849.w853740
