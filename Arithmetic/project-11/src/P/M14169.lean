import P.M21349

noncomputable section

namespace w403962.w897473

open Polynomial

section
variable {K : Type} [Field K]

def w109559 (a : ℕ) : K[X][X] →+* K[X][X] :=
  eval₂RingHom (mapRingHom C) (C X * X ^ a)

private theorem w343365 (a : ℕ) (u : K[X][X]) (m i : ℕ) :
    ((w109559 a u).coeff m).coeff i =
      if a * i ≤ m then (u.coeff i).coeff (m - a * i) else 0 := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add]
    split_ifs <;> simp
  | monomial i' c =>
    have h : w109559 a (monomial i' c) = (c.map C * C (X ^ i')) * X ^ (a * i') := by
      rw [w109559, coe_eval₂RingHom, eval₂_monomial, coe_mapRingHom, mul_pow, ← C_pow,
        ← pow_mul]
      ring
    rw [h, coeff_mul_X_pow', coeff_monomial]
    by_cases hi : i = i'
    · subst hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all
    · have hi' : i' ≠ i := Ne.symm hi
      split_ifs <;> simp only [coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_zero] <;> simp_all

private theorem w705764 {a n : ℕ} {u : K[X][X]} (hu : w476273 a (n : ℤ) u) :
    (w109559 a u).natDegree ≤ n := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
  ext i
  rw [w343365, coeff_zero]
  split_ifs with h
  · by_cases hc : u.coeff i = 0
    · simp [hc]
    · have h' : (u.coeff i).natDegree + a * i ≤ n := by exact_mod_cast hu i hc
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rfl

private theorem w987950 {a i : ℕ} {u : K[X][X]} (hc : u.coeff i ≠ 0) :
    (u.coeff i).natDegree + a * i ≤ (w109559 a u).natDegree ∧ w109559 a u ≠ 0 := by
  have h : (w109559 a u).coeff ((u.coeff i).natDegree + a * i) ≠ 0 := fun h => by
    have := congrArg (coeff · i) h
    simp only [w343365, Nat.le_add_left, ite_true, Nat.add_sub_cancel,
      coeff_zero] at this
    exact leadingCoeff_ne_zero.mpr hc this
  exact ⟨le_natDegree_of_ne_zero h, fun h0 => h (by rw [h0, coeff_zero])⟩

private theorem w898030 {a : ℕ} {u : K[X][X]}
    (h : (w109559 a u).natDegree ≤ a * u.natDegree) : w476273 a (a * u.natDegree : ℕ) u :=
  fun i hi => by exact_mod_cast (w987950 hi).1.trans h

theorem w202688 : w897473.w958597 := by
  intro K _ a N G G₁ G₂ hG h₁ h₂ hN hw
  have w974735 := w705764 hw
  have l₁ := w987950 (a := a) (h₁.coeff_natDegree ▸ one_ne_zero)
  have l₂ := w987950 (a := a) (h₂.coeff_natDegree ▸ one_ne_zero)
  rw [h₁.coeff_natDegree, natDegree_one, zero_add] at l₁
  rw [h₂.coeff_natDegree, natDegree_one, zero_add] at l₂
  rw [← hN, hG, h₁.natDegree_mul h₂, map_mul, natDegree_mul l₁.2 l₂.2, mul_add] at w974735
  exact ⟨w898030 (by omega), w898030 (by omega)⟩

end

end w403962.w897473
