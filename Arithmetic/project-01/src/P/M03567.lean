import Mathlib
set_option autoImplicit false

namespace w858682.w114293
open Matrix NumberField MvPolynomial
open Fintype (card)
open Module (finrank)

theorem v807956 {F I H κ : Type} [Field F] (v : AbsoluteValue F ℝ) [Fintype I] [DecidableEq I] [Nonempty I] [Fintype H] [Fintype κ] {c : ℝ}
    (hs : ∀ (f : Equiv.Perm I → F) t, (∀ s, v (f s) ≤ t) → v (∑ s, f s) ≤ c * t) (b : κ → I → F) (e : H × I ≃ κ) :
    ∃ J : κ → I, v (∏ h, (of fun i => b (e (h, i))).det) ≤ c ^ card H * v (∏ k, b k (J k)) := by
  choose J w513829 using fun k => Finite.exists_max fun i => v (b k i)
  refine ⟨J, ?_⟩
  rw [map_prod, map_prod, ← e.prod_comp fun k => v (b k (J k)), Fintype.prod_prod_type, ← Finset.card_univ, ← Finset.prod_const,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun h _ => ?_
  rw [← det_transpose, det_apply']
  refine hs _ _ fun s => ?_
  rw [map_mul, map_prod, v.map_units_intCast, one_mul]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun i _ => w513829 _ _
theorem w272342 {F I : Type} [Field F] (v : AbsoluteValue F ℝ) [Fintype I] [DecidableEq I] (f : Equiv.Perm I → F) (t : ℝ)
    (h : ∀ s, v (f s) ≤ t) : v (∑ s, f s) ≤ (card I ^ card I : ℕ) * t :=
  (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ t fun s _ => h s).trans ((nsmul_eq_mul _ _).trans_le
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Fintype.card_perm.trans_le (Nat.factorial_le_pow _))) ((v.nonneg _).trans (h 1)))))
theorem w974497 {F I : Type} [Field F] [NumberField F] (w : FinitePlace F) [Fintype I] [DecidableEq I] (f : Equiv.Perm I → F) (t : ℝ)
    (h : ∀ s, w.1 (f s) ≤ t) : w.1 (∑ s, f s) ≤ 1 * t :=
  (Finset.sum_induction f (w.1 · ≤ t) (fun a b p q => (w.add_le a b).trans (max_le p q))
    ((map_zero _).trans_le ((w.1.nonneg _).trans (h 1))) fun s _ => h s).trans_eq (one_mul t).symm
theorem w553964 {x : ℝ} (h : 0 < x) : 2 * Real.log x ≤ x := by
  have := Real.log_le_sub_one_of_pos (half_pos h)
  rw [Real.log_div h.ne' two_ne_zero] at this
  linarith [Real.log_two_lt_d9]
theorem w107538 {R σ F : Type} [CommRing R] [CommRing F] [Algebra R F] (x : σ → F) (q : MvPolynomial σ R) (P : Polynomial R) (l : σ) :
    aeval x (pderiv l (Polynomial.aeval q P)) = Polynomial.aeval (aeval x q) P.derivative * aeval x (pderiv l q) := by
  rw [Derivation.map_aeval, smul_eq_mul, map_mul, Polynomial.aeval_algHom_apply]
theorem w265827 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {z : F} (i : IsIntegral ℤ z) : w z ≤ 1 := by
  obtain ⟨_, p, rfl⟩ := w
  exact FinitePlace.norm_le_one F p (⟨z, i⟩ : 𝓞 F)
theorem w181772 {F : Type} [Field F] [NumberField F] {g b : ℕ} (d : finrank ℚ F ≤ g) (w277002 : 0 < b) {z : F} (i : IsIntegral ℤ z)
    (h : ∀ v : InfinitePlace F, v z ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval z P = 0 ∧ Polynomial.aeval z P.derivative ≠ 0 := by
  have e := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ i
  refine ⟨minpoly ℤ z, ((minpoly.monic i).natDegree_map (algebraMap ℤ ℚ)).ge.trans ((e ▸ minpoly.natDegree_le z).trans d), fun k => ?_,
    minpoly.aeval _ _, ?_⟩
  · have := Embeddings.coeff_bdd_of_norm_le (A := ℂ) (x := z) (fun φ => h (.mk φ)) k
    rw [e, Polynomial.coeff_map, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, ← Int.cast_abs, ← Nat.cast_natAbs,
      max_eq_left (Nat.one_le_cast.2 w277002)] at this
    refine le_trans (by exact_mod_cast this) ?_
    rw [pow_add, pow_mul]
    exact Nat.mul_le_mul ((Nat.pow_le_pow_right w277002 d).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g))
      ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos d))
  have := Polynomial.Separable.aeval_derivative_ne_zero (Algebra.IsSeparable.isSeparable ℚ z) (minpoly.aeval ℚ z)
  rwa [e, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at this

end w858682.w114293
