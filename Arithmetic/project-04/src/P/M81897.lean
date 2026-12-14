import P.M72690

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace w258468.w453556.W
open MvPolynomial IntermediateField Set w803620
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {y : σ → K} {i : σ} {O : ValuationSubring K}
theorem w389279 (d : w220459 k O y i) (q : MvPolynomial σ k) : O.valuation (aeval y q) ≤ 1 := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    by_cases z : a = 0
    · simp [z]
    · exact (d.2.2 _ (C_ne_zero.2 z) (by simp)).le
  | add p q hp hq =>
    rw [map_add]
    exact O.valuation.map_add_le hp hq
  | mul_X p j hp =>
    rw [map_mul, map_mul]
    refine mul_le_one' hp ?_
    by_cases e : i = j
    · rw [aeval_X, ← e]
      exact d.2.1.le
    · exact (d.2.2 _ (X_ne_zero j) (by simpa [vars_X] using e)).le
variable (y i) in
theorem v121985 (n : ℕ) : ∀ p ≠ (0 : MvPolynomial σ k), p.totalDegree < n → ∃ a ≤ p.totalDegree, ∀ O, w220459 k O y i → O.valuation (aeval y p) = O.valuation (y i) ^ a := by
  induction n with
  | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro p p0 h
    have e := divMonomial_add_modMonomial_single p i
    by_cases z : p.modMonomial (Finsupp.single i 1) = 0
    · rw [z, add_zero] at e
      generalize p.divMonomial (Finsupp.single i 1) = q at e
      subst e
      have q0 := right_ne_zero_of_mul p0
      rw [totalDegree_mul_of_isDomain (X_ne_zero i) q0, totalDegree_X] at h ⊢
      obtain ⟨a, l, ha⟩ := ih q q0 (by omega)
      exact ⟨a + 1, by omega, fun O d => by rw [map_mul, map_mul, aeval_X, ha O d, pow_succ']⟩
    · refine ⟨0, Nat.zero_le _, fun O d => ?_⟩
      have u := d.2.2 _ z fun m => by
        obtain ⟨α, a, b⟩ := (mem_vars_iff_mem_support i).1 m
        exact mem_support_iff.1 a (coeff_modMonomial_of_le p (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 b))))
      rw [← e, map_add, pow_zero, ← u]
      refine O.valuation.map_add_eq_of_lt_right ?_
      rw [u, map_mul, map_mul, aeval_X]
      exact mul_lt_one_of_lt_of_le d.2.1 (w389279 d _)
theorem v585129 (d : w220459 k O y i) : 0 < O.valuation (y i) := O.valuation.pos_iff.2 (d.1.1.ne_zero i)
variable (i) in
theorem w097097 (c : adjoin k (range y)) (c0 : c ≠ 0) : ∃ m : ℤ, ∀ O, w220459 k O y i → O.valuation (c : K) = O.valuation (y i) ^ m := by
  obtain ⟨p, q, e⟩ := (mem_adjoin_range_iff k y c).1 c.2
  have n := div_ne_zero_iff.1 (e.symm.trans_ne fun z => c0 (Subtype.ext z))
  obtain ⟨a, -, ha⟩ := v121985 y i _ p (fun z => n.1 (by rw [z, map_zero])) (Nat.lt_succ_self _)
  obtain ⟨b, -, hb⟩ := v121985 y i _ q (fun z => n.2 (by rw [z, map_zero])) (Nat.lt_succ_self _)
  exact ⟨a - b, fun O d => by rw [e, map_div₀, ha O d, hb O d, zpow_sub₀ (v585129 d).ne', zpow_natCast, zpow_natCast]⟩
theorem v224196 {R : Type} [CommRing R] (O : ValuationSubring K) {φ : R →+* K} (inj : Function.Injective φ) {Q : Polynomial R} (w828684 : Q ≠ 0) {θ : K} (t0 : θ ≠ 0) (h : Q.eval₂ φ θ = 0) :
    ∃ a b t, Q.coeff a ≠ 0 ∧ Q.coeff b ≠ 0 ∧ 0 < t ∧ t ≤ Q.natDegree ∧ O.valuation (φ (Q.coeff a)) = O.valuation (φ (Q.coeff b)) * O.valuation θ ^ t := by
  obtain ⟨j, m, w382937⟩ := Finset.exists_max_image Q.support (fun n => O.valuation (φ (Q.coeff n) * θ ^ n)) (Polynomial.nonempty_support_iff.2 w828684)
  obtain ⟨j', m', e⟩ : ∃ j' ∈ Q.support \ {j}, O.valuation (φ (Q.coeff j') * θ ^ j') = O.valuation (φ (Q.coeff j) * θ ^ j) := by
    by_contra! q
    have := O.valuation.map_sum_eq_of_lt m fun n u => (w382937 n (Finset.mem_sdiff.1 u).1).lt_of_ne (q n u)
    rw [Polynomial.eval₂_eq_sum, Polynomial.sum] at h
    rw [h, map_zero, eq_comm, map_eq_zero] at this
    exact mul_ne_zero ((map_ne_zero_iff φ inj).2 (Polynomial.mem_support_iff.1 m)) (pow_ne_zero j t0) this
  rw [Finset.mem_sdiff, Finset.mem_singleton] at m'
  obtain ⟨m', ne⟩ := m'
  clear w382937
  wlog lt : j' < j generalizing j j'
  · exact this j' m' j e.symm m (Ne.symm ne) (by omega)
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt lt
  refine ⟨j', _, t + 1, Polynomial.mem_support_iff.1 m', Polynomial.mem_support_iff.1 m, t.succ_pos, le_trans (by omega) (Polynomial.le_natDegree_of_mem_supp _ m),
    mul_right_cancel₀ (pow_ne_zero j' ((map_ne_zero O.valuation).2 t0)) ?_⟩
  rw [map_mul, map_mul, map_pow, map_pow] at e
  rw [e, mul_assoc, ← pow_add, add_comm (t + 1), add_assoc]
theorem v498322 [FiniteDimensional (adjoin k (range y)) K] (d : w220459 k O y i) {π : K} (u : w369767 O π) {s : ℕ} (hs : Module.finrank (adjoin k (range y)) K ≤ s) : O.valuation π ^ s ≤ O.valuation (y i) := by
  obtain ⟨a, b, t, a0, w277002, t0, w344057, e⟩ := v224196 O (algebraMap (adjoin k (range y)) K).injective (minpoly.ne_zero_of_finite _ π) u.1 (minpoly.aeval _ π)
  obtain ⟨m, hm⟩ := w097097 i _ (div_ne_zero a0 w277002)
  have q : O.valuation π ^ t = O.valuation (y i) ^ m := by
    rw [← hm O d]
    exact (eq_div_of_mul_eq ((map_ne_zero O.valuation).2 ((map_ne_zero _).2 w277002)) ((mul_comm _ _).trans e.symm)).trans (map_div₀ _ _ _).symm
  have m0 : 0 < m := (zpow_lt_one_iff_right_of_lt_one₀ (v585129 d) d.2.1).1 (q.ge.trans_lt (pow_lt_one₀ zero_le u.2.1 t0.ne'))
  exact (pow_le_pow_right_of_le_one' u.2.1.le (w344057.trans ((minpoly.natDegree_le π).trans hs))).trans (q.le.trans ((zpow_le_zpow_right_of_le_one₀ (v585129 d) d.2.1.le m0).trans_eq (zpow_one _)))
theorem w361913 [FiniteDimensional (adjoin k (range y)) K] (h : ∀ O, w220459 k O y i → ∃ h, O.valuation h = 1 ∧ ∀ O', w220459 k O' y i → O' = O ∨ O'.valuation h < 1) :
    {O | w220459 k O y i}.encard ≤ Module.finrank (adjoin k (range y)) K := by
  classical
  choose h h1 h2 using fun O : {O | w220459 k O y i} => h O.1 O.2
  have li : LinearIndependent (adjoin k (range y)) h := linearIndependent_iff'.2 fun T c z j w353001 => of_not_not fun n => by
    choose! m hm using w097097 (k := k) (y := y) i
    obtain ⟨a, w845128, w544947⟩ := Finset.exists_min_image (T.filter fun b => c b ≠ 0) (fun b => m (c b)) ⟨j, Finset.mem_filter.2 ⟨w353001, n⟩⟩
    rw [Finset.mem_filter] at w845128
    have v : ∀ b, a.1.valuation (c b • h b) = a.1.valuation (c b : K) * a.1.valuation (h b) := fun b => map_mul _ _ _
    have p : 0 < a.1.valuation (c a • h a) := by
      rw [v, h1, mul_one, hm _ w845128.2 _ a.2]
      exact zpow_pos (v585129 a.2) _
    have := a.1.valuation.map_sum_eq_of_lt (f := fun b => c b • h b) w845128.1 fun b u => by
      rw [Finset.mem_sdiff, Finset.mem_singleton] at u
      by_cases w277002 : c b = 0
      · rwa [w277002, zero_smul, map_zero]
      rw [v, v, h1, hm _ w845128.2 _ a.2, hm _ w277002 _ a.2]
      exact (mul_le_mul' (zpow_le_zpow_right_of_le_one₀ (v585129 a.2) a.2.2.1.le (w544947 b (Finset.mem_filter.2 ⟨u.1, w277002⟩))) le_rfl).trans_lt
        (mul_lt_mul_of_pos_left ((h2 b a.1 a.2).resolve_left fun q => u.2 (Subtype.ext q.symm)) (zpow_pos (v585129 a.2) _))
    rw [z, map_zero] at this
    exact p.ne this
  have := li.finite
  have := Fintype.ofFinite {O | w220459 k O y i}
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact Nat.cast_le.2 li.fintype_card_le_finrank
theorem opt {s : ℕ} {θ : K} {A : MvPolynomial (Option σ) k} (w160042 : A ≠ 0) (l : A.totalDegree ≤ s) (h : aeval (fun o : Option σ => o.elim θ y) A = 0) :
    ∃ Q : Polynomial (MvPolynomial σ k), Q ≠ 0 ∧ Q.natDegree ≤ s ∧ (∀ n, (Q.coeff n).totalDegree ≤ s) ∧ Q.eval₂ (aeval y : MvPolynomial σ k →ₐ[k] K) θ = 0 := by
  refine ⟨optionEquivLeft k σ A, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 w160042, (natDegree_optionEquivLeft _ _).trans_le ((degreeOf_le_totalDegree _ _).trans l),
    fun n => (totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans l, Eq.trans ?_ h⟩
  clear w160042 l h
  induction A using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p n hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases n <;> simp
omit [Fintype σ] [DecidableEq σ] in
theorem dim [CharZero k] [Finite ι] {x : ι → K} (top : adjoin k (range x) = ⊤) (tb : IsTranscendenceBasis k y) {s : ℕ} (h : ∀ θ ∈ Submodule.span k (range x),
    ∃ Q : Polynomial (MvPolynomial σ k), Q ≠ 0 ∧ Q.natDegree ≤ s ∧ (∀ n, (Q.coeff n).totalDegree ≤ s) ∧ Q.eval₂ (aeval y : MvPolynomial σ k →ₐ[k] K) θ = 0) :
    FiniteDimensional (adjoin k (range y)) K ∧ Module.finrank (adjoin k (range y)) K ≤ s := by
  have al := tb.isAlgebraic_field
  have t2 : adjoin (adjoin k (range y)) (range x) = ⊤ := adjoin_eq_top_of_adjoin_eq_top k top
  have fd : FiniteDimensional (adjoin k (range y)) K := by
    have := (finite_range x).to_subtype
    have := finiteDimensional_adjoin (K := adjoin k (range y)) (S := range x) fun a _ => (al.1 a).isIntegral
    rw [t2] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  have : CharZero (adjoin k (range y)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have := Field.finite_intermediateField_of_exists_primitive_element (adjoin k (range y)) K (Field.exists_primitive_element _ _)
  obtain ⟨θ, hθ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun E : {E : IntermediateField (adjoin k (range y)) K // E ≠ ⊤} =>
    (Subalgebra.toSubmodule (E.1.restrictScalars k).toSubalgebra).comap (Submodule.span k (range x)).subtype) fun E q =>
      E.2 (top_le_iff.1 (t2.ge.trans (adjoin_le_iff.2 fun a m => q.ge (show (⟨a, Submodule.subset_span m⟩ : Submodule.span k (range x)) ∈ ⊤ from trivial))))
  have w823203 : adjoin (adjoin k (range y)) {θ.1} = ⊤ := of_not_not fun q => hθ ⟨_, q⟩ (mem_adjoin_simple_self _ θ.1)
  obtain ⟨Q, w828684, l, -, e⟩ := h θ.1 θ.2
  let φ : MvPolynomial σ k →+* adjoin k (range y) := (aeval y : MvPolynomial σ k →ₐ[k] K).toRingHom.codRestrict _ fun p =>
    algebra_adjoin_le_adjoin k _ ((Algebra.adjoin_range_eq_range_aeval k y).ge ⟨p, rfl⟩)
  refine ⟨fd, ?_⟩
  rw [← (Field.primitive_element_iff_minpoly_natDegree_eq _ θ.1).1 w823203]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ((Polynomial.eval₂_map φ _ _).trans e)) ((Polynomial.map_ne_zero_iff fun a b q => tb.1 (congrArg Subtype.val q)).2 w828684)).trans
    (Polynomial.natDegree_map_le.trans l)
end w258468.w453556.W
