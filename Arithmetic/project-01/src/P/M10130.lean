import Mathlib
set_option autoImplicit false

open MvPolynomial

namespace w341306.w618655.w171972
variable {ι L : Type} [Field L] [CharZero L] (y : ι → L)

theorem w972899 {t : L} (h : t ∈ IntermediateField.adjoin ℚ (Set.range y)) :
    ∃ P Q : MvPolynomial ι ℤ, aeval y Q ≠ 0 ∧ aeval y P = aeval y Q * t := by
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ⟨X i, 1, by simp, by simp⟩
  | algebraMap q =>
    have : (q.den : L) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
    exact ⟨q.num, q.den, by rwa [map_natCast], by rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def, mul_div_cancel₀ _ this]⟩
  | add a b _ _ ha hb =>
    obtain ⟨P, Q, h, e⟩ := ha
    obtain ⟨P', Q', h', e'⟩ := hb
    exact ⟨P * Q' + P' * Q, Q * Q', by rw [map_mul]; exact mul_ne_zero h h', by
      rw [map_add, map_mul, map_mul, map_mul, e, e']; ring⟩
  | inv a _ ha =>
    obtain ⟨P, Q, h, e⟩ := ha
    by_cases a0 : a = 0
    · exact ⟨0, 1, by simp, by simp [a0]⟩
    · exact ⟨Q, P, e ▸ mul_ne_zero h a0, by rw [e, mul_inv_cancel_right₀ a0]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨P, Q, h, e⟩ := ha
    obtain ⟨P', Q', h', e'⟩ := hb
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero h h', by rw [map_mul, map_mul, e, e']; ring⟩

theorem clear (μ : Polynomial (IntermediateField.adjoin ℚ (Set.range y))) :
    ∃ (q : Polynomial (MvPolynomial ι ℤ)) (Q : MvPolynomial ι ℤ), aeval y Q ≠ 0 ∧
      q.map (aeval y : _ →ₐ[ℤ] L).toRingHom = Polynomial.C (aeval y Q) * μ.map (algebraMap _ L) := by
  induction μ using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨P, Q, h, e⟩ := ha
    obtain ⟨P', Q', h', e'⟩ := hb
    refine ⟨P * Polynomial.C Q' + P' * Polynomial.C Q, Q * Q', by rw [map_mul]; exact mul_ne_zero h h', ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e, e', Polynomial.map_C, Polynomial.map_C, map_mul, map_mul,
      Polynomial.map_add]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  | monomial n c =>
    obtain ⟨P, Q, h, e⟩ := w972899 y c.2
    refine ⟨Polynomial.monomial n P, Q, h, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.C_mul_monomial]
    exact congrArg _ e

theorem v717013 {t : L} (h : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) t) :
    ∃ q : Polynomial (MvPolynomial ι ℤ), (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).eval t = 0 ∧
      (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).derivative.eval t ≠ 0 := by
  obtain ⟨q, Q, h0, e⟩ := clear y (minpoly _ t)
  refine ⟨q, ?_, ?_⟩
  · rw [e, Polynomial.eval_mul, Polynomial.eval_map_algebraMap, minpoly.aeval, mul_zero]
  · rw [e, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    exact mul_ne_zero h0 ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval _ _))

omit [CharZero L] in
theorem v784864 {t : L} (q : Polynomial (MvPolynomial ι ℤ)) (h0 : (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).eval t = 0)
    (h1 : (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).derivative.eval t ≠ 0) {b : ℕ} (hb : q.natDegree < b) :
    (fun k : Fin b => aeval y (q.coeff k)) ≠ 0 ∧ ∑ k : Fin b, aeval y (q.coeff k) * t ^ (k : ℕ) = 0 := by
  refine ⟨fun z => h1 ?_, ?_⟩
  · have : q.map (aeval y : _ →ₐ[ℤ] L).toRingHom = 0 := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      by_cases hk : k < b
      · exact congrFun z ⟨k, hk⟩
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    rw [this, map_zero, Polynomial.eval_zero]
  · rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ hb, Finset.sum_range] at h0
    exact h0

omit [CharZero L] in
theorem opt (t : L) (q : Polynomial (MvPolynomial ι ℤ)) : ∃ R : MvPolynomial (Option ι) ℤ,
    aeval (fun o : Option ι => o.elim t y) R = (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).eval t ∧
    aeval (fun o : Option ι => o.elim t y) (pderiv none R) = (q.map (aeval y : _ →ₐ[ℤ] L).toRingHom).derivative.eval t := by
  classical
  induction q using Polynomial.induction_on' with
  | add a b ha hb =>
    obtain ⟨R, e, f⟩ := ha
    obtain ⟨R', e', f'⟩ := hb
    exact ⟨R + R', by rw [map_add, e, e', Polynomial.map_add, Polynomial.eval_add], by
      rw [map_add, map_add, f, f', Polynomial.map_add, map_add, Polynomial.eval_add]⟩
  | monomial n c =>
    have z : pderiv none (rename some c) = 0 := pderiv_eq_zero_of_notMem_vars fun h => by
      obtain ⟨i, -, hi⟩ := mem_vars_rename _ _ h
      cases hi
    have e : aeval (fun o : Option ι => o.elim t y) (rename some c) = aeval y c := aeval_rename _ _ _
    refine ⟨rename some c * X none ^ n, ?_, ?_⟩
    · rw [map_mul, e, map_pow, aeval_X, Polynomial.map_monomial, Polynomial.eval_monomial]; rfl
    · rw [pderiv_mul, z, zero_mul, zero_add, pderiv_pow, pderiv_X_self, mul_one, map_mul, e, map_mul, map_pow, aeval_X, map_natCast,
        Polynomial.map_monomial, Polynomial.derivative_monomial, Polynomial.eval_monomial, mul_assoc]; rfl

theorem v113546 [DecidableEq ι] (t : L) (D : Derivation ℚ L L) (a : ι) (hD : ∀ i, D (y i) = if a = i then 1 else 0)
    (R : MvPolynomial (Option ι) ℤ) : aeval (fun o : Option ι => o.elim t y) (pderiv (some a) R) +
      D t * aeval (fun o : Option ι => o.elim t y) (pderiv none R) = D (aeval (fun o : Option ι => o.elim t y) R) := by
  induction R using MvPolynomial.induction_on with
  | C z => rw [pderiv_C, pderiv_C, aeval_C, map_zero, eq_intCast, D.map_intCast, mul_zero, add_zero]
  | add p q hp hq => simp only [map_add, ← hp, ← hq]; ring
  | mul_X p o hp =>
    have : aeval (fun o : Option ι => o.elim t y) (pderiv (some a) (X o : MvPolynomial (Option ι) ℤ)) +
        D t * aeval (fun o : Option ι => o.elim t y) (pderiv none (X o : MvPolynomial (Option ι) ℤ)) =
        D (aeval (fun o : Option ι => o.elim t y) (X o : MvPolynomial (Option ι) ℤ)) := by
      cases o with
      | none => simp
      | some i => by_cases h : a = i <;> simp [hD, h, Pi.single_apply, eq_comm]
    rw [pderiv_mul, pderiv_mul, map_mul (aeval _) p, D.leibniz, ← this, ← hp]
    simp only [map_add, map_mul, smul_eq_mul]
    ring

end w341306.w618655.w171972
