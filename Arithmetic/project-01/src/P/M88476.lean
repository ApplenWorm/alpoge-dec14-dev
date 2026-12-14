import Mathlib
set_option autoImplicit false

namespace w675311.K.w672972
open Matrix Set Module Submodule

theorem v485831 {L : Type} [Field L] {v : AbsoluteValue L ℝ} (w173738 : IsNonarchimedean v) {P : Polynomial L} (m : P.Monic) (c : ∀ i, v (P.coeff i) ≤ 1) {x : L} (z : P.eval x = 0) :
    v x ≤ 1 := not_lt.1 fun h => by
  rw [m.as_sum, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum, add_eq_zero_iff_eq_neg] at z
  have := Finset.sum_induction (s := Finset.range P.natDegree) (fun i => (Polynomial.C (P.coeff i) * Polynomial.X ^ i).eval x) (fun y => v y < v x ^ P.natDegree)
    (fun a b u w => (w173738 a b).trans_lt (max_lt u w)) (by rw [map_zero]; positivity) fun i u => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, map_mul, map_pow]
      exact (mul_le_of_le_one_left (by positivity) (c i)).trans_lt (pow_lt_pow_right₀ h (Finset.mem_range.1 u))
  rw [← v.map_neg, ← z, map_pow] at this
  exact this.false
theorem v208596 {P G : Type} [Fintype G] [Nonempty G] (F : P → ℝ) : ∑ᶠ q : P × G, F q.1 = Fintype.card G * ∑ᶠ p, F p := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_curry _ ((h.prod finite_univ).subset fun q u => ⟨u, trivial⟩), mul_finsum]
    simp [finsum_eq_sum_of_fintype]
  · rw [finsum_of_infinite_support h, mul_zero]
    exact finsum_of_infinite_support fun u => h ((u.image Prod.fst).subset fun p w => ⟨(p, Classical.arbitrary G), w, rfl⟩)
variable {K ι : Type} [Field K] {s : ℕ} {f : Fin s → ι} {S : Matrix ι (Fin s) K}
theorem ev (h : S.submatrix f id = 1) (c : Fin s → K) (i : Fin s) : (∑ j, c j • Sᵀ j) (f i) = c i := by
  simp [show ∀ j, S (f i) j = (1 : Matrix _ _ K) i j from congrFun (congrFun h i), one_apply]
theorem v430934 (h : S.submatrix f id = 1) : LinearIndependent K Sᵀ := Fintype.linearIndependent_iff.2 fun c z i => (ev h c i).symm.trans (congrFun z _)
theorem w118672 (h : S.submatrix f id = 1) {S' : Matrix ι (Fin s) K} (h' : S'.submatrix f id = 1) (l : span K (range S'ᵀ) ≤ span K (range Sᵀ)) : S' = S := transpose_injective (funext fun j => by
  obtain ⟨c, e⟩ := (mem_span_range_iff_exists_fun K).1 (l (subset_span ⟨j, rfl⟩))
  have : ∀ i, c i = (1 : Matrix _ _ K) i j := fun i => (ev h c i).symm.trans ((congrFun e _).trans (congrFun (congrFun h' i) j))
  simp only [← e, this, one_apply, ite_smul, one_smul, zero_smul]
  exact (Finset.sum_ite_eq' _ j _).trans (by simp))
theorem w897455 [Fintype ι] (N : Submodule K (ι → K)) : ∃ (f : Fin (finrank K N) → ι) (S : Matrix ι (Fin (finrank K N)) K), S.submatrix f id = 1 ∧ span K (range Sᵀ) = N := by
  obtain ⟨S, hS⟩ : ∃ S : Matrix ι (Fin (finrank K N)) K, Sᵀ = of fun j => (finBasis K N j).1 := ⟨_, transpose_transpose _⟩
  have l : LinearIndependent K Sᵀ.row := hS ▸ (finBasis K N).linearIndependent.map' N.subtype N.ker_subtype
  obtain ⟨κ, a, i, e, l'⟩ := exists_linearIndependent' K S.row
  have := Fintype.ofInjective a i
  have ε : Fin (finrank K N) ≃ κ := Fintype.equivOfCardEq (by rw [← finrank_span_eq_card l', e, ← rank_eq_finrank_span_row, ← rank_transpose, l.rank_matrix])
  have u := (isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := S.submatrix (a ∘ ε) id)).1 (l'.comp ε ε.injective))
  have o : (S * (S.submatrix (a ∘ ε) id)⁻¹).submatrix (a ∘ ε) id = 1 := mul_nonsing_inv _ u
  refine ⟨_, _, o, eq_of_le_of_finrank_eq (span_le.2 (range_subset_iff.2 fun j => ?_)) ((finrank_span_eq_card (v430934 o)).trans (Fintype.card_fin _))⟩
  rw [transpose_mul, show ((S.submatrix (a ∘ ε) id)⁻¹ᵀ * Sᵀ) j = ∑ c, (S.submatrix (a ∘ ε) id)⁻¹ᵀ j c • Sᵀ c from funext fun _ => by simp [mul_apply], hS]
  exact sum_mem fun c _ => N.smul_mem _ (finBasis K N c).2

end w675311.K.w672972
