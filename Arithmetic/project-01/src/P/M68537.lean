module

public import P.M44117

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v074912
open MvPolynomial

private lemma w130408 {R ι : Type} [CommRing R] (S : Finset ι) (g : ι → Polynomial R)
    (k : ι → ℕ) (hg : ∀ i, (g i).natDegree ≤ 1) :
    (∏ i ∈ S, g i ^ k i).natDegree ≤ ∑ i ∈ S, k i ∧
      (∏ i ∈ S, g i ^ k i).coeff (∑ i ∈ S, k i) = ∏ i ∈ S, (g i).coeff 1 ^ k i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    have w462571 : (g a ^ k a).natDegree ≤ k a := by
      simpa using Polynomial.natDegree_pow_le_of_le (k a) (hg a)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add w462571 ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le w462571 ih.1, ih.2]
    congr 1
    simpa using Polynomial.coeff_pow_of_natDegree_le (m := k a) (hg a)

private lemma w873861 {k A ι : Type} [CommRing k] [CommRing A] [Algebra k A] [Fintype ι]
    (g : ι → Polynomial A) (e : ι → k) (hg : ∀ i, (g i).natDegree ≤ 1)
    (he : ∀ i, (g i).coeff 1 = algebraMap k A (e i)) (f : MvPolynomial ι k) (d : ℕ) (hf : f.totalDegree ≤ d) :
    (aeval g f).natDegree ≤ d ∧
      (aeval g f).coeff d = algebraMap k A (eval e (homogeneousComponent d f)) := by
  classical
  have w295639 : ∀ s : ι →₀ ℕ, (∏ i, g i ^ s i).natDegree ≤ s.degree ∧
      (∏ i, g i ^ s i).coeff s.degree = algebraMap k A (∏ i, e i ^ s i) := by
    intro s
    have h := w130408 Finset.univ g (fun i => s i) hg
    rw [Finsupp.degree_eq_sum]
    refine ⟨h.1, ?_⟩
    rw [h.2, map_prod]
    simp [he]
  have hsum : aeval g f = ∑ s ∈ f.support, Polynomial.C (algebraMap k A (f.coeff s)) * ∏ i, g i ^ s i := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Polynomial.algebraMap_apply]
  have w795580 : ∀ s ∈ f.support, s.degree ≤ d := fun s hs => (le_totalDegree hs).trans hf
  refine ⟨?_, ?_⟩
  · rw [hsum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((w295639 s).1.trans (w795580 s hs))
  · rw [hsum, Polynomial.finsetSum_coeff, homogeneousComponent_apply, map_sum, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Polynomial.coeff_C_mul, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    split_ifs with h
    · rw [← h, (w295639 s).2, map_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((w295639 s).1.trans_lt (lt_of_le_of_ne (w795580 s hs) h)),
        mul_zero]

private lemma w321573 {k ι : Type} [CommRing k] {P : MvPolynomial ι k}
    (hP : P ≠ 0) : homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  obtain ⟨s, hs, w361782⟩ := Finset.exists_mem_eq_sup P.support (support_nonempty.mpr hP) fun s => s.sum fun _ e => e
  intro h
  have w795580 : s.degree = P.totalDegree := w361782.symm
  have hc := congrArg (fun p => p.coeff s) h
  exact mem_support_iff.mp hs (by simpa [coeff_homogeneousComponent, w795580] using hc)

private lemma w310208 {k ι : Type} [CommRing k] [Fintype ι] {T : MvPolynomial ι k} {d : ℕ}
    (hT : T.IsHomogeneous d) (c : k) (x : ι → k) : eval (c • x) T = c ^ d * eval x T := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i, s i = d := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply]
    exact (hT.degree_eq_sum_deg_support hs).symm
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

private lemma w359478 {k σ : Type} [CommRing k] (y : σ → k) (T : MvPolynomial (Option σ) k) :
    eval y (bind₁ (fun o : Option σ => o.elim 1 X) T) = eval (fun o : Option σ => o.elim 1 y) T := by
  change eval₂Hom (RingHom.id k) y _ = eval₂Hom (RingHom.id k) _ T
  rw [eval₂Hom_bind₁]
  refine congrArg (fun v => eval₂Hom (RingHom.id k) v T) (funext fun o => ?_)
  cases o <;> simp

private lemma w339270 {k σ : Type} [CommRing k] [Nontrivial k] (T : MvPolynomial (Option σ) k) :
    (bind₁ (fun o : Option σ => o.elim 1 X) T).totalDegree ≤ T.totalDegree := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun o _ => ?_).trans (le_totalDegree hs))
  refine (totalDegree_pow _ _).trans (le_of_le_of_eq (Nat.mul_le_mul_left _ ?_) (mul_one _))
  cases o
  · simp
  · exact (totalDegree_X _).le

private lemma w433701 {k σ : Type} [Field k] [Infinite k] [Fintype σ] {T : MvPolynomial (Option σ) k}
    {d : ℕ} (hT : T.IsHomogeneous d) (h0 : T ≠ 0) : bind₁ (fun o : Option σ => o.elim 1 X) T ≠ 0 := by
  intro h
  have hX : (X none : MvPolynomial (Option σ) k) * T = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, eval_X, map_zero]
    by_cases hx : x none = 0
    · rw [hx, zero_mul]
    · have hxy : x = x none • fun o : Option σ => o.elim 1 fun i => x (some i) / x none := by
        funext o
        cases o <;> simp [hx, mul_div_cancel₀]
      have w107972 := congrArg (eval fun i => x (some i) / x none) h
      rw [w359478, map_zero] at w107972
      rw [hxy, w310208 hT, w107972, mul_zero, mul_zero]
  rcases mul_eq_zero.mp hX with hX | hX
  · exact X_ne_zero _ hX
  · exact h0 hX

theorem w384854 : w344978 := by
  intro w494155 k K σ _ _ _ _ _ t z P D hP w795580 w432456
  classical
  have : Infinite k := Infinite.of_injective Nat.cast Nat.cast_injective
  have hT : (homogeneousComponent P.totalDegree P).IsHomogeneous P.totalDegree :=
    homogeneousComponent_isHomogeneous _ _
  obtain ⟨n, hn, w713276⟩ := w494155 k σ _ D (w433701 hT (w321573 hP))
    ((w339270 _).trans (hT.totalDegree_le.trans w795580))
  rw [w359478] at w713276
  refine ⟨n, hn, ?_⟩
  set A := Algebra.adjoin k (Set.range fun i => z i - (n i : K) * t)
  let w : σ → A := fun i => ⟨z i - (n i : K) * t, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let g : Option σ → Polynomial A :=
    fun o => o.elim Polynomial.X fun i => Polynomial.C (n i : A) * Polynomial.X + Polynomial.C (w i)
  let e : Option σ → k := fun o => o.elim 1 fun i => (n i : k)
  have hg : ∀ o, (g o).natDegree ≤ 1 := by
    intro o
    cases o
    · exact Polynomial.natDegree_X_le
    · exact Polynomial.natDegree_linear_le
  have he : ∀ o, (g o).coeff 1 = algebraMap k A (e o) := by
    intro o
    cases o <;> simp [g, e]
  obtain ⟨w382668, w515405⟩ := w873861 g e hg he P P.totalDegree le_rfl
  have w833937 : Polynomial.aeval t (aeval g P) = 0 := by
    have hcomp : ((Polynomial.aeval t).restrictScalars k).comp (aeval g) = aeval fun o : Option σ => o.elim t z := by
      rw [comp_aeval]
      congr 1
      funext o
      cases o <;> simp [g, w]
    have := DFunLike.congr_fun hcomp P
    rw [w432456] at this
    simpa using this
  refine ⟨Polynomial.C (algebraMap k A (eval e (homogeneousComponent P.totalDegree P))⁻¹) * aeval g P, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one P.totalDegree
      ((Polynomial.natDegree_C_mul_le _ _).trans w382668) ?_
    rw [Polynomial.coeff_C_mul, w515405, ← map_mul, inv_mul_cancel₀ w713276, map_one]
  · rw [Polynomial.eval₂_mul]
    exact mul_eq_zero_of_right _ (by rwa [Polynomial.aeval_def] at w833937)

end w439130.V.w618655.v074912
