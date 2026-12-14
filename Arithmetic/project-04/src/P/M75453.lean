import Mathlib

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace w399838.K.w415322
open MvPolynomial Matrix Set Function
variable {k σ τ ι : Type} [Field k] {r e d D : ℕ}

theorem w224598 {f g : MvPolynomial σ k} {a b : ℕ} (p : f.totalDegree ≤ a) (q : g.totalDegree ≤ b) : (f * g).totalDegree ≤ a + b :=
  (totalDegree_mul f g).trans (add_le_add p q)
theorem w668019 {s : Finset ι} {f : ι → MvPolynomial σ k} (h : ∀ i ∈ s, (f i).totalDegree ≤ d) : (∏ i ∈ s, f i).totalDegree ≤ s.card * d :=
  (totalDegree_finset_prod s f).trans (Finset.sum_le_card_nsmul s _ d h)
theorem w882192 {f g : MvPolynomial σ k} (p : f.totalDegree ≤ d) (q : g.totalDegree ≤ d) : (f - g).totalDegree ≤ d :=
  (totalDegree_sub f g).trans (max_le p q)
theorem w250676 {y : τ → MvPolynomial σ k} (h : ∀ i, (y i).totalDegree ≤ 1) (c : MvPolynomial τ k) :
    (aeval y c).totalDegree ≤ c.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m u => (w224598 (totalDegree_C _).le ((totalDegree_finset_prod _ _).trans
    (Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))))).trans ?_
  simpa [Finsupp.sum] using le_totalDegree u
theorem w501091 [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (MvPolynomial σ k)} (h : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card ι * d := by
  rw [det_apply']
  exact totalDegree_finsetSum_le fun p _ => (w224598 ((congrArg totalDegree (map_intCast (C : k →+* _) _).symm).trans (totalDegree_C _)).le
    (w668019 fun i _ => h _ _)).trans_eq (zero_add _)
theorem v010477 (μ : Polynomial (MvPolynomial τ k)) (h : {t : k | (μ.eval (C t)).totalDegree ≤ D}.Infinite) (l : ℕ) :
    (μ.coeff l).totalDegree ≤ D := Finset.sup_le fun m u => by_contra fun n => by
  have := congrArg (·.coeff l) (Polynomial.eq_zero_of_infinite_isRoot (∑ j ∈ μ.support, Polynomial.monomial j ((μ.coeff j).coeff m))
    (h.mono fun t a => by
      have := coeff_eq_zero_of_totalDegree_lt (d := m) (lt_of_le_of_lt a (not_le.1 n))
      rw [Polynomial.eval_eq_sum, Polynomial.sum, coeff_sum] at this
      simp only [← map_pow, mul_comm _ (C _), coeff_C_mul] at this
      simpa [Polynomial.eval_finsetSum, mul_comm] using this))
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_zero] at this
  rw [if_pos (Polynomial.mem_support_iff.2 fun z => by simp [z] at u)] at this
  exact mem_support_iff.1 u this
section
variable {A B : Type} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B] [Fintype ι] {b : ι → B}
theorem w373856 [DecidableEq ι] (n : b ≠ 0) {g : B} {M : Matrix ι ι A} (h : ∀ i, g * b i = ∑ j, M i j • b j) :
    Polynomial.aeval g M.charpoly = 0 := by
  rw [← Polynomial.eval_map_algebraMap, ← charpoly_map, eval_charpoly]
  exact exists_mulVec_eq_zero_iff.1 ⟨b, n, funext fun i => by
    simp [sub_mulVec, h, mulVec, dotProduct, Algebra.smul_def, diagonal_apply, sub_mul]⟩
omit [IsDomain B] in
theorem w700363 [Algebra.IsIntegral A B] (sp : ∀ x, ∃ c : ι → A, x = ∑ j, c j • b j) (p : Ideal A) (S : Finset (Ideal B))
    (h : ∀ Q ∈ S, Q.IsPrime ∧ Q.comap (algebraMap A B) = p) : S.card ≤ Fintype.card ι := by
  classical
  obtain rfl | ⟨Q₀, q⟩ := S.eq_empty_or_nonempty
  · simp
  have : p.IsPrime := (h _ q).2 ▸ (h _ q).1.comap _
  choose u u1 w780697 using fun Q : S => SetLike.not_le_iff_exists.1 fun z : (S.erase Q).inf id ≤ Q.1 =>
    let ⟨Q', a, l⟩ := (h _ Q.2).1.inf_le'.1 z
    have := (h _ (Finset.mem_of_mem_erase a)).1
    (Ideal.IsIntegral.comap_lt_comap (R := A) (I := Q') (lt_of_le_of_ne l (Finset.ne_of_mem_erase a))).ne
      ((h _ (Finset.mem_of_mem_erase a)).2.trans (h _ Q.2).2.symm)
  choose c hc using fun Q => sp (u Q)
  rw [← Fintype.card_coe, ← Module.finrank_fintype_fun_eq_card (A ⧸ p) (η := ι)]
  refine LinearIndependent.fintype_card_le_finrank (b := fun Q j => Ideal.Quotient.mk p (c Q j)) (Fintype.linearIndependent_iff.2 fun a z Q => ?_)
  choose a' e using fun Q => Ideal.Quotient.mk_surjective (a Q)
  have m : ∀ x, Ideal.Quotient.mk p x = 0 ↔ algebraMap A B x ∈ Q.1 := fun x => by rw [Ideal.Quotient.eq_zero_iff_mem, ← (h _ Q.2).2]; rfl
  have : ∑ Q', a' Q' • u Q' ∈ Q.1 := by
    simp only [hc, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact sum_mem fun j _ => by
      rw [← Finset.sum_smul, Algebra.smul_def]
      exact Ideal.mul_mem_right _ _ ((m _).1 (by simpa [e] using congrFun z j))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ Q), Ideal.add_mem_iff_left Q.1 (sum_mem fun Q' w => Submodule.smul_of_tower_mem _ _
    (Finset.inf_le (f := id) (Finset.mem_erase.2 ⟨Subtype.coe_ne_coe.2 (Finset.ne_of_mem_erase w).symm, Q.2⟩) (u1 Q'))), Algebra.smul_def] at this
  exact (e Q).symm.trans ((m _).2 (((h _ Q.2).1.mem_or_mem this).resolve_right (w780697 Q)))
theorem w487219 [IsDomain A] [UniqueFactorizationMonoid A] [IsNoetherianRing B] [FaithfulSMul A B] [Algebra.IsIntegral A B] {f : B} (n : f ≠ 0) :
    (minpoly A f).coeff 0 ≠ 0 ∧ ∀ Q ∈ (Ideal.span {f}).minimalPrimes, ∃ π ∈ UniqueFactorizationMonoid.factors ((minpoly A f).coeff 0),
      Q.comap (algebraMap A B) = .span {π} := by
  have i := Algebra.IsIntegral.isIntegral (R := A) f
  have n0 : (minpoly A f).coeff 0 ≠ 0 := fun z => n (by
    simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible i)
      (Polynomial.X_dvd_iff.2 z)) (minpoly.aeval A f))
  refine ⟨n0, fun Q q => ?_⟩
  have := q.1.1
  have m : (minpoly A f).coeff 0 ∈ Q.comap (algebraMap A B) := Ideal.coeff_zero_mem_comap_of_root_mem (q.1.2 (Ideal.subset_span rfl))
    (minpoly.aeval A f)
  obtain ⟨w, e⟩ := (UniqueFactorizationMonoid.factors_prod n0).symm
  obtain ⟨π, a, l⟩ := (Ideal.IsPrime.multiset_prod_mem_iff_exists_mem (this.comap _) _).1 (e ▸ Ideal.mul_mem_right _ _ m)
  have p := UniqueFactorizationMonoid.prime_of_factor π a
  have := (Ideal.span_singleton_prime p.ne_zero).2 p
  refine ⟨π, a, by_contra fun z => ?_⟩
  obtain ⟨Q', l1, _, w079641⟩ := Ideal.exists_ideal_lt_liesOver_of_lt (q := Q.under A) Q (lt_of_le_of_ne ((Ideal.span_singleton_le_iff_mem _).2 l) (Ne.symm z))
  have := (add_le_add (Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.2 (Ideal.ne_bot_of_liesOver_of_ne_bot
    (Ideal.span_singleton_eq_bot.not.2 p.ne_zero) Q'))) le_rfl).trans ((Ideal.height_add_one_le_of_lt_of_isPrime l1).trans
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ Q q))
  rw [Ideal.height_bot] at this
  exact absurd this (by decide)
end
theorem v182749 [Infinite k] {B : Type} [CommRing B] [IsDomain B] [Algebra (MvPolynomial τ k) B] [FaithfulSMul (MvPolynomial τ k) B] [Fintype ι]
    {b : ι → B} (n : b ≠ 0) {g : B} {M : Matrix ι ι (MvPolynomial τ k)} (h : ∀ i, g * b i = ∑ j, M i j • b j)
    (t : ∀ i j, (M i j).totalDegree ≤ d) (l : ℕ) : ((minpoly (MvPolynomial τ k) g).coeff l).totalDegree ≤ Fintype.card ι * d := by
  classical
  have v := minpoly.isIntegrallyClosed_dvd ⟨_, M.charpoly_monic, w373856 n h⟩ (w373856 n h)
  refine v010477 _ (((Polynomial.finite_setOf_isRoot M.charpoly_monic.ne_zero).preimage (C_injective τ k).injOn).infinite_compl.mono
    fun s z => (totalDegree_le_of_dvd_of_isDomain (Polynomial.eval_dvd v) z).trans ((congrArg _ (eval_charpoly _ _)).trans_le
      (w501091 fun i j => w882192 ?_ (t i j)))) l
  rw [scalar_apply, diagonal_apply]
  split_ifs <;> simp

def v156606 (v : Fin (r + 1) → k) : MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) k := aeval fun i => X i + C (v i) * X 0
theorem w887732 (v : Fin (r + 1) → k) (c) : (v156606 v c).totalDegree ≤ c.totalDegree := w250676 (fun i => (totalDegree_add _ _).trans
  (max_le (totalDegree_X _).le (w224598 (totalDegree_C _).le (totalDegree_X _).le))) c
theorem w222008 {v : Fin (r + 1) → k} (h : v 0 = 0) (c) : v156606 (-v) (v156606 v c) = c :=
  AlgHom.congr_fun (algHom_ext (f := (v156606 (-v)).comp (v156606 v)) (g := .id _ _) fun i => by simp [v156606, h]) c
theorem w428034 (c : MvPolynomial (Fin r) k) : finSuccEquiv k r (rename Fin.succ c) = .C c :=
  AlgHom.congr_fun (algHom_ext (f := (finSuccEquiv k r).toAlgHom.comp (rename Fin.succ)) (g := Polynomial.CAlgHom) fun i => by
    simp [finSuccEquiv_X_succ]) c
theorem w059128 (c : MvPolynomial (Fin (r + 1)) k) (l : ℕ) : ((finSuccEquiv k r c).coeff l).totalDegree ≤ c.totalDegree - l := by
  by_cases z : (finSuccEquiv k r c).coeff l = 0
  exacts [by simp [z], Nat.le_sub_of_add_le (totalDegree_coeff_finSuccEquiv_add_le c l z)]
theorem w751162 (c : MvPolynomial (Fin (r + 1)) k) : (finSuccEquiv k r c).natDegree ≤ c.totalDegree :=
  (natDegree_finSuccEquiv c).trans_le (degreeOf_le_totalDegree c 0)
theorem v454453 [Infinite k] {π : MvPolynomial (Fin (r + 1)) k} (n : π ≠ 0) : ∃ (v : Fin (r + 1) → k) (u : k), v 0 = 0 ∧
    (finSuccEquiv k r (v156606 v (C u * π))).coeff π.totalDegree = 1 := by
  classical
  have h : homogeneousComponent π.totalDegree π ≠ 0 := by
    obtain ⟨m, a, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 n) fun s : Fin (r + 1) →₀ ℕ => s.sum fun _ e => e
    exact fun z => mem_support_iff.1 a ((if_pos e.symm).symm.trans ((coeff_homogeneousComponent _ _ m).symm.trans (congrArg (·.coeff m) z)))
  obtain ⟨x, hx⟩ := not_forall.1 fun c => mul_ne_zero (X_ne_zero 0) h (MvPolynomial.funext (q := 0) c)
  rw [map_mul, eval_X, map_zero, ← Ne, mul_ne_zero_iff] at hx
  have q : ∀ w : Fin (r + 1) → k, (aeval (fun i => Polynomial.C (w i) * .X) π).coeff π.totalDegree =
      eval w (homogeneousComponent π.totalDegree π) := fun w => by
    rw [aeval_def, eval₂_eq, homogeneousComponent_apply, map_sum, Finset.sum_filter, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← map_pow, ← map_prod, Polynomial.algebraMap_eq,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, eval_monomial, mul_ite, mul_one, mul_zero, eq_comm]
    rfl
  let v : Fin (r + 1) → k := Fin.cons 0 fun i => x i.succ / x 0
  obtain ⟨u, e⟩ : ∃ u, (finSuccEquiv k r (v156606 v π)).coeff π.totalDegree = C u := ⟨_, totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 ((w059128 _ _).trans_eq (Nat.sub_eq_zero_of_le (w887732 v π))))⟩
  have w := congrArg (·.coeff π.totalDegree) (AlgHom.congr_fun (algHom_ext (f := (Polynomial.aeval (Polynomial.C (x 0) * .X)).comp
    ((Polynomial.mapAlgHom (aeval 0)).comp ((finSuccEquiv k r).toAlgHom.comp (v156606 v)))) (g := aeval fun i => Polynomial.C (x i) * .X) fun i => by
      cases i using Fin.cases <;> simp [v156606, v, finSuccEquiv_apply, ← mul_assoc, ← Polynomial.C_mul, hx.1]) π)
  simp only [q, AlgHom.comp_apply, ← Polynomial.comp_eq_aeval, Polynomial.comp_C_mul_X_coeff, Polynomial.coe_mapAlgHom, Polynomial.coeff_map] at w
  replace w := left_ne_zero_of_mul ((congrArg (fun z => aeval (0 : Fin r → k) z * _) e).symm.trans w |>.trans_ne hx.2)
  refine ⟨v, u⁻¹, rfl, ?_⟩
  rw [C_mul', map_smul, map_smul, Polynomial.coeff_smul, e, ← C_mul', ← C_mul, inv_mul_cancel₀ (by simpa using w), C_1]
theorem v040221 {π : MvPolynomial (Fin (r + 1)) k} (m : (finSuccEquiv k r π).Monic) (t : π.totalDegree ≤ (finSuccEquiv k r π).natDegree)
    (c : MvPolynomial (Fin (r + 1)) k) : ∃ c₀, c₀.totalDegree ≤ c.totalDegree ∧ (finSuccEquiv k r c₀).degree < (finSuccEquiv k r π).degree ∧
      π ∣ c - c₀ := by
  obtain ⟨q, hq⟩ : ∃ q, finSuccEquiv k r c = q := ⟨_, rfl⟩
  induction q using Polynomial.degree_lt_wf.induction generalizing c with | _ q ih
  by_cases z : q.degree < (finSuccEquiv k r π).degree
  · exact ⟨c, le_rfl, hq ▸ z, by simp⟩
  have l := not_lt.1 z
  obtain ⟨c₀, a, b, w⟩ := ih _ (Polynomial.div_wf_lemma ⟨l, fun e => z (by
    rw [e, Polynomial.degree_zero]; exact bot_lt_iff_ne_bot.2 (Polynomial.degree_ne_bot.2 m.ne_zero))⟩ m)
      (c - π * (rename Fin.succ q.leadingCoeff * X 0 ^ (q.natDegree - (finSuccEquiv k r π).natDegree))) (by
        simp only [map_sub, map_mul, map_pow, hq, w428034, finSuccEquiv_X_zero])
  refine ⟨c₀, a.trans (w882192 le_rfl ((w224598 t (w224598 ((totalDegree_rename_le _ _).trans (hq ▸ w059128 c q.natDegree :))
    (totalDegree_X_pow _ _).le)).trans ?_)), b, (dvd_sub_left (dvd_mul_right π _)).1 (by rwa [sub_right_comm] at w)⟩
  have := Polynomial.natDegree_le_natDegree l
  have := hq ▸ w751162 c
  omega
theorem w381272 [Infinite k] {π : MvPolynomial (Fin (r + 1)) k} (n : π ≠ 0) (u : ¬ IsUnit π) : ∃ y : Fin r → MvPolynomial (Fin (r + 1)) k,
    (∀ i, (y i).totalDegree ≤ 1) ∧ (∀ c : MvPolynomial (Fin r) k, π ∣ aeval y c → c = 0) ∧ ∀ c, ∃ c' : Fin π.totalDegree → MvPolynomial (Fin r) k,
      (∀ l, (c' l).totalDegree ≤ c.totalDegree) ∧ π ∣ c - ∑ l, aeval y (c' l) * X 0 ^ (l : ℕ) := by
  obtain ⟨v, w, v0, e⟩ := v454453 n
  have t := (w887732 v (C w * π)).trans ((w224598 (totalDegree_C w).le le_rfl).trans_eq (zero_add _))
  have m := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _ ((w751162 _).trans t) e
  have g := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((w751162 _).trans t) (e.trans_ne one_ne_zero)
  have a : ∀ c, aeval (fun i : Fin r => v156606 (-v) (X i.succ)) c = v156606 (-v) (rename Fin.succ c) := fun c =>
    (comp_aeval_apply _ (v156606 (-v)) c).symm.trans (congrArg _ (AlgHom.congr_fun (algHom_ext fun i => by simp) c))
  refine ⟨fun i => v156606 (-v) (X i.succ), fun i => (w887732 _ _).trans (totalDegree_X _).le, fun c h => by_contra fun z => u ?_, fun c => ?_⟩
  · have := map_dvd (finSuccEquiv k r) (map_dvd (v156606 (- -v)) h)
    rw [a, w222008 (by simp [v0]), w428034, neg_neg] at this
    rw [C_mul', map_smul, map_smul] at g
    rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((g.ge.trans (Polynomial.natDegree_smul_le _ _)).trans
      ((Polynomial.natDegree_le_of_dvd this (Polynomial.C_ne_zero.2 z)).trans_eq (Polynomial.natDegree_C c))))] at n ⊢
    exact (C_ne_zero.1 n).isUnit.map C
  obtain ⟨c₀, p, q, s⟩ := v040221 m (t.trans g.ge) (v156606 v c)
  rw [Polynomial.degree_eq_natDegree m.ne_zero, g] at q
  refine ⟨fun l => (finSuccEquiv k r c₀).coeff l, fun l => (w059128 _ _).trans ((Nat.sub_le _ _).trans (p.trans (w887732 v c))), ?_⟩
  have := map_dvd (v156606 (-v)) s
  rw [map_sub, w222008 v0, w222008 v0, show c₀ = ∑ l : Fin π.totalDegree, rename Fin.succ ((finSuccEquiv k r c₀).coeff l) * X 0 ^ (l : ℕ) from
    (finSuccEquiv k r).injective (by
      simp only [map_sum, map_mul, map_pow, w428034, finSuccEquiv_X_zero, Polynomial.C_mul_X_pow_eq_monomial]
      exact ((Polynomial.sum_fin (fun i a => Polynomial.monomial i a) (by simp) q).trans (Polynomial.sum_monomial_eq _)).symm)] at this
  simp only [map_sum, map_mul, map_pow, ← a, show v156606 (-v) (X 0) = X 0 by simp [v156606, v0]] at this
  exact (dvd_mul_left π _).trans this

end w399838.K.w415322
