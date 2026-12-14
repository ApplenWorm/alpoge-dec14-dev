import P.M93254

set_option autoImplicit false
noncomputable section
namespace w581521.E
open Polynomial

namespace w582454
theorem w776436 {r : ℝ} (hr : 0 < r) : ∃ w : AbsoluteValue ℂ[X] ℝ, IsNonarchimedean w ∧
    (∀ a i, a.coeff i ≠ 0 → r ^ i ≤ w a) ∧ ∀ a M, 0 ≤ M → (∀ i, a.coeff i ≠ 0 → r ^ i ≤ M) → w a ≤ M := by
  classical
  have h : IsNonarchimedean (AbsoluteValue.trivial : AbsoluteValue ℂ ℝ) := fun a b => by
    by_cases e : a = 0
    · simp [e]
    · refine le_max_of_le_left ?_
      by_cases e' : a + b = 0 <;> simp [e, e']
  haveI := gaussNorm_isAbsoluteValue h hr
  refine ⟨IsAbsoluteValue.toAbsoluteValue (gaussNorm AbsoluteValue.trivial r), isNonarchimedean_gaussNorm _ h hr.le,
    fun a i e => ?_, fun a M h0 e => ?_⟩
  · simpa [e] using le_gaussNorm (AbsoluteValue.trivial : AbsoluteValue ℂ ℝ) a hr.le i
  · obtain ⟨i, hi⟩ := exists_eq_gaussNorm (AbsoluteValue.trivial : AbsoluteValue ℂ ℝ) r a
    refine hi.le.trans ?_
    by_cases e' : a.coeff i = 0
    · simpa [e'] using h0
    · simpa [e'] using e i e'
theorem w713612 {R : Type} [CommRing R] {w : AbsoluteValue R ℝ} (hw : IsNonarchimedean w) {c : ℝ} (hc : 0 < c) {f g : R[X]}
    (hg : g.Monic) (h : g ∣ f) (h1 : 1 ≤ w f.leadingCoeff) (h2 : ∀ i ≤ f.natDegree, w (f.coeff i) ≤ c ^ (f.natDegree - i)) :
    w (g.coeff 0) ≤ c ^ g.natDegree := by
  obtain ⟨i, hi⟩ := exists_eq_gaussNorm w c f
  have h3 : f.gaussNorm w c ≤ c ^ f.natDegree := by
    rcases le_or_gt i f.natDegree with e | e
    · exact hi.le.trans ((mul_le_mul_of_nonneg_right (h2 i e) (by positivity)).trans_eq (pow_sub_mul_pow c e))
    · rw [hi, coeff_eq_zero_of_natDegree_lt e, map_zero, zero_mul]
      positivity
  obtain ⟨q, rfl⟩ := h
  rw [leadingCoeff_monic_mul hg] at h1
  rw [gaussNorm_mul hw hc, hg.natDegree_mul' fun e => by simp [e] at h1; linarith, pow_add] at h3
  have h4 := le_gaussNorm w g hc.le 0
  rw [pow_zero, mul_one] at h4
  exact le_of_mul_le_mul_right ((mul_le_mul h4 ((le_mul_of_one_le_left (by positivity) h1).trans (le_gaussNorm w q hc.le _))
    (by positivity) ((w.nonneg _).trans h4)).trans h3) (by positivity)
theorem w209159 {k : ℕ} {g f f' : ℂ[X][X]} {D : ℂ[X]} (hg : g.Monic) (w586492 : g.coeff 0 ≠ 0) (g1 : g.natDegree ≠ 0)
    (hf : f.Monic) (h : g ∣ f) (h1 : ∀ i, (f.coeff i).natDegree ≤ k * (f.natDegree - i)) (hf' : f'.Monic)
    (h' : g ∣ f'.comp (C D * X)) (h2 : ∀ i, (X ^ (k + 1)) ^ (f'.natDegree - i) ∣ f'.coeff i) (hD : D.coeff 0 ≠ 0) : False := by
  obtain ⟨w, w247127, w187560, w850106⟩ := w776436 two_pos
  obtain ⟨v, v1, v2, v3⟩ := w776436 (r := 2⁻¹) (by positivity)
  have a1 := w713612 w247127 (c := 2 ^ k) (by positivity) hg h (by rw [hf, map_one]) fun i _ => w850106 _ _ (by positivity) fun j e => by
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_two ((le_natDegree_of_ne_zero e).trans (h1 i))
  have d1 : v D = 1 := le_antisymm (v3 _ _ zero_le_one fun j _ => pow_le_one₀ (by positivity) (by norm_num))
    ((pow_zero _).ge.trans (v2 D 0 hD))
  have d2 : (f'.comp (C D * X)).natDegree = f'.natDegree := by
    rw [natDegree_comp, natDegree_C_mul_X _ fun e => hD (by rw [e, coeff_zero]), mul_one]
  have a2 := w713612 v1 (c := 2⁻¹ ^ (k + 1)) (by positivity) hg h' (by
    rw [leadingCoeff, d2, comp_C_mul_X_coeff, hf'.coeff_natDegree, one_mul, map_pow, d1, one_pow]) fun i _ => by
      rw [d2, comp_C_mul_X_coeff, map_mul, map_pow, d1, one_pow, mul_one, ← pow_mul]
      exact v3 _ _ (by positivity) fun j e => pow_le_pow_of_le_one (by positivity) (by norm_num)
        (not_lt.1 fun e' => e (X_pow_dvd_iff.1 (pow_mul (X : ℂ[X]) _ _ ▸ h2 i) j e'))
  have a3 := (pow_le_pow_iff_right₀ one_lt_two).1 (((w187560 _ _ (leadingCoeff_ne_zero.2 w586492)).trans a1).trans_eq (pow_mul _ _ _).symm)
  have w560602 := (pow_le_pow_iff_right_of_lt_one₀ (by positivity) (by norm_num)).1
    (((v2 _ _ (leadingCoeff_ne_zero.2 w586492)).trans a2).trans_eq (pow_mul _ _ _).symm)
  rw [add_mul] at w560602
  omega

theorem v559849 {σ : Type} {q : MvPolynomial σ ℂ} (h : q ≠ 0) : ∃ s, MvPolynomial.aeval s q ≠ (0 : ℂ) :=
  not_forall.1 fun e => h (MvPolynomial.funext fun s => (e s).trans (map_zero _).symm)
section
variable {e : ℕ} {F : Type} [Field F] [Algebra ℂ F] [Algebra (MvPolynomial (Fin e) ℂ) F]
def w104045 (e k : ℕ) [Algebra (MvPolynomial (Fin e) ℂ) F] (u : F) : Prop := ∃ f : (MvPolynomial (Fin e) ℂ)[X], f.Monic ∧ aeval u f = 0 ∧
  ∀ τ : Fin e → ℂ[X], (∀ i, (τ i).natDegree ≤ 1) → ∀ i, (MvPolynomial.aeval τ (f.coeff i)).natDegree ≤ k * (f.natDegree - i)
theorem w690218 [IsScalarTower ℂ (MvPolynomial (Fin e) ℂ) F] [FaithfulSMul (MvPolynomial (Fin e) ℂ) F] {ι : Type} [Fintype ι]
    {k δ : ℕ} (u : ι → F) (h1 : LinearIndependent ℂ u) (hi : ∀ l, IsIntegral (MvPolynomial (Fin e) ℂ) (u l))
    (h2 : ∀ c : ι → ℂ, w104045 e k (∑ l, c l • u l))
    (h3 : ∀ s : Fin (δ + 1) → ι, ¬ LinearIndependent (MvPolynomial (Fin e) ℂ) (u ∘ s)) : Fintype.card ι ≤ δ * (k + 1) ^ e := by
  classical
  by_contra! hn
  obtain ⟨S, S1, w649985⟩ := exists_maximal_linearIndepOn (MvPolynomial (Fin e) ℂ) u
  have w831177 : Fintype.card S ≤ δ := not_lt.1 fun h => by
    obtain ⟨s⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin (δ + 1)).trans_le h)
    exact h3 (fun i => s i) (LinearIndependent.comp S1 s s.injective)
  have w005260 : ∀ l, ∃ a : MvPolynomial (Fin e) ℂ, a ≠ 0 ∧ a • u l ∈ Submodule.span (MvPolynomial (Fin e) ℂ) (u '' S) := fun l =>
    (em (l ∈ S)).elim (fun h => ⟨1, one_ne_zero, Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, h, rfl⟩)⟩) (w649985 l)
  choose d d0 d1 using w005260
  have w672972 : ∀ l, ∃ c : S → MvPolynomial (Fin e) ℂ, ∑ i, c i • u i = (∏ l, d l) • u l := fun l => by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Set.image_eq_range, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_smul]
    exact Submodule.smul_mem _ _ (d1 l)
  choose c hc using w672972
  obtain ⟨s, hs⟩ := v559849 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => d0 l)
  generalize ∏ l, d l = D at hc hs
  let sh : MvPolynomial (Fin e) ℂ →ₐ[ℂ] MvPolynomial (Fin e) ℂ := MvPolynomial.aeval fun i => .X i + .C (s i)
  obtain ⟨t, t1, t0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := Fintype.linearCombination ℂ
    fun l (q : S × (Fin e → Fin (k + 1))) => (sh (c l q.1)).coeff (Finsupp.equivFunOnFinite.symm fun i => q.2 i)) (by
      simpa using (Nat.mul_le_mul_right _ w831177).trans_lt hn))
  obtain ⟨f, f1, f2, w207706⟩ := h2 t
  have x0 : ∑ l, t l • u l ≠ 0 := fun h => t0 (funext (Fintype.linearIndependent_iff.1 h1 t h))
  have x1 : D • ∑ l, t l • u l = ∑ i : S, (∑ l, t l • c l i) • u i := by
    simp only [Finset.smul_sum, smul_comm D, ← hc, Finset.sum_smul, smul_assoc]
    exact Finset.sum_comm
  generalize ∑ l, t l • u l = x at f2 x0 x1
  have w596062 : IsIntegral (MvPolynomial (Fin e) ℂ) x := ⟨f, f1, f2⟩
  obtain ⟨y, hy⟩ := v559849 (q := (minpoly (MvPolynomial (Fin e) ℂ) x).coeff 0) fun h => x0 (by
    simpa using aeval_eq_zero_of_dvd_aeval_eq_zero (irreducible_X.dvd_symm (minpoly.irreducible w596062) (X_dvd_iff.2 h))
      (minpoly.aeval _ x))
  let τ : MvPolynomial (Fin e) ℂ →ₐ[ℂ] ℂ[X] := MvPolynomial.aeval fun i => C (y i - s i) * X + C (s i)
  have w565506 : ∀ (z : ℂ) q, (τ q).eval z = MvPolynomial.aeval (fun i => (y i - s i) * z + s i) q := fun z q =>
    DFunLike.congr_fun (MvPolynomial.algHom_ext (f := (aeval z).comp τ) fun i => by simp [τ]) q
  have w381718 : ∀ i, X ^ (k + 1) ∣ τ (∑ l, t l • c l i) := fun i => by
    rw [show τ = (MvPolynomial.aeval fun i => C (y i - s i) * X).comp sh from MvPolynomial.algHom_ext fun i => by simp [τ, sh],
      AlgHom.comp_apply, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.dvd_sum fun β hβ => Dvd.dvd.mul_left ?_ _
    obtain ⟨j, hj⟩ : ∃ j, k + 1 ≤ β j := by
      by_contra! h
      refine MvPolynomial.mem_support_iff.1 hβ ?_
      simpa [Fintype.linearCombination_apply, MvPolynomial.coeff_sum] using congrFun t1 (i, fun j => ⟨β j, h j⟩)
    exact ((pow_dvd_pow_of_dvd (dvd_mul_left _ _) _).trans (pow_dvd_pow _ hj)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  let B := Algebra.adjoin (MvPolynomial (Fin e) ℂ) (Set.range u)
  haveI : Module.Finite (MvPolynomial (Fin e) ℂ) B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range u) (Set.forall_mem_range.2 hi)
  let z : B := ∑ i : S, (∑ l, t l • c l i) • ⟨u i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain ⟨p, p1, -, p2, w042049⟩ := LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero _
    (Algebra.lmul (MvPolynomial (Fin e) ℂ) B z) ((Ideal.span {X ^ (k + 1)}).comap τ.toRingHom) (by
      rintro _ ⟨b, rfl⟩
      show z * b ∈ _
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_mul_assoc]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.2 (w381718 i)) trivial)
  rw [aeval_algHom_apply, map_eq_zero_iff _ Algebra.lmul_injective] at w042049
  have w182631 : aeval x (p.comp (C D * X)) = 0 := by
    rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, x1.trans (show _ = B.val z by simp [z]),
      aeval_algHom_apply, w042049, map_zero]
  have g1 := minpoly.monic w596062
  refine w209159 (k := k) (D := τ D) (g1.map τ.toRingHom) (fun h => hy ?_) (by
      rw [g1.natDegree_map]; exact (minpoly.natDegree_pos w596062).ne')
    (f1.map τ.toRingHom) (Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd w596062 f2)) (fun i => ?_) (p1.map τ.toRingHom)
    ((Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd w596062 w182631)).trans (dvd_of_eq (by simp [map_comp]))) (fun i => ?_) ?_
  · rw [coeff_map] at h
    simpa using (w565506 1 _).symm.trans ((congrArg (eval 1) h).trans eval_zero)
  · rw [coeff_map, f1.natDegree_map]
    exact w207706 _ (fun _ => natDegree_linear_le) i
  · rw [coeff_map, p1.natDegree_map, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    exact Ideal.le_comap_pow _ _ (p2 i)
  · rw [coeff_zero_eq_eval_zero, w565506]
    simpa using hs
end
end w582454

open w582454 in
theorem v750528 : v019152 := by
  intro e k δ F _ _ j E V hj hV hE _ _
  classical
  have x0 : j (.X 0) ≠ 0 := (map_ne_zero_iff _ hj).2 (MvPolynomial.X_ne_zero _)
  let ψ : MvPolynomial (Fin e) ℂ →ₐ[ℂ] F := MvPolynomial.aeval fun i => j (.X i.succ) / j (.X 0)
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower ℂ (MvPolynomial (Fin e) ℂ) F := IsScalarTower.of_algebraMap_eq fun c => (ψ.commutes c).symm
  have hψ : ∀ i, algebraMap (MvPolynomial (Fin e) ℂ) F (.X i) = j (.X i.succ) / j (.X 0) := fun i => MvPolynomial.aeval_X _ i
  let β : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] (MvPolynomial (Fin e) ℂ)[X] := MvPolynomial.aeval (Fin.cons X fun i => X * C (.X i))
  have w704652 : ∀ a, aeval (j (.X 0)) (β a) = j a := DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := ((aeval (j (.X 0))).restrictScalars ℂ).comp β) (Fin.cases (by simp [β]) fun i => by simp [β, hψ, div_mul_cancel₀ _ x0]))
  have w564077 : β (.X 0) = X := MvPolynomial.aeval_X _ _
  have w113818 : ∀ q, ∃ (N : ℕ) (a : _), β a = X ^ N * q := fun q => by
    have ad : ∀ q q', (∃ (N : ℕ) (a : _), β a = X ^ N * q) → (∃ (N : ℕ) (a : _), β a = X ^ N * q') →
        ∃ (N : ℕ) (a : _), β a = X ^ N * (q + q') := fun q q' ⟨N, a, h⟩ ⟨N', a', h'⟩ =>
      ⟨N + N', .X 0 ^ N' * a + .X 0 ^ N * a', by simp only [map_add, map_mul, map_pow, h, h', w564077]; ring⟩
    induction q using Polynomial.induction_on with
    | C r =>
      induction r using MvPolynomial.induction_on with
      | C c => exact ⟨0, .C c, by simp [β]⟩
      | add r r' h h' => rw [C_add]; exact ad _ _ h h'
      | mul_X r i h => exact h.elim fun N ⟨a, h⟩ => ⟨N + 1, a * .X i.succ, by rw [map_mul, h]; simp [β]; ring⟩
    | add q q' h h' => exact ad _ _ h h'
    | monomial n r h => exact h.elim fun N ⟨a, h⟩ => ⟨N, a * .X 0, by rw [map_mul, h, w564077]; ring⟩
  have tr : ∀ q : (MvPolynomial (Fin e) ℂ)[X], aeval (j (.X 0)) q = 0 → q = 0 := fun q h => by
    obtain ⟨N, a, ha⟩ := w113818 q
    rw [(map_eq_zero_iff _ hj).1 ((w704652 a).symm.trans (by rw [ha, map_mul, h, mul_zero])), map_zero] at ha
    exact (mul_eq_zero.1 ha.symm).resolve_left (pow_ne_zero _ X_ne_zero)
  haveI : FaithfulSMul (MvPolynomial (Fin e) ℂ) F := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((injective_iff_map_eq_zero _).2 fun r h => C_eq_zero.1 (tr _ ((aeval_C _ r).trans h)))
  let w117276 : MvPolynomial (Fin (e + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin e) ℂ := MvPolynomial.aeval (Fin.cons 1 .X)
  have d1 : ∀ (a : MvPolynomial (Fin (e + 1)) ℂ) n, a.IsHomogeneous n → algebraMap _ F (w117276 a) = j a / j (.X 0) ^ n := fun a n h => by
    show (ψ.comp w117276) a = _
    rw [show ψ.comp w117276 = MvPolynomial.aeval fun i => j (.X i) / j (.X 0) from MvPolynomial.algHom_ext
      (Fin.cases (by simp [w117276, x0]) fun i => by simp [w117276, ψ]), DFunLike.congr_fun (MvPolynomial.aeval_unique j) a,
      MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun α hα => ?_
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, ← h.degree_eq_sum_deg_support hα, mul_div_assoc,
      Function.comp]
  have wd : ∀ x ∈ V, w104045 e k (x / j (.X 0) ^ k) := fun x hx => by
    obtain ⟨m, a, a1, a2⟩ := (hV x hx).1
    have h1 := ofFn_degree_lt fun i => w117276 (a i)
    refine ⟨X ^ m + ofFn m fun i => w117276 (a i), monic_X_pow_add h1, ?_, fun τ hτ i => ?_⟩
    · rw [← zero_div ((j (.X 0) ^ k) ^ m), ← a2, ofFn_eq_sum_monomial, map_add, map_sum, aeval_X_pow, add_div, div_pow,
        Finset.sum_div]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [aeval_monomial, d1 _ _ (a1 i), div_pow, div_mul_div_comm, pow_mul, pow_sub_mul_pow _ i.2.le]
      rfl
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow, coeff_add, coeff_X_pow]
    rcases lt_or_ge i m with h | h
    · rw [if_neg h.ne, zero_add, ofFn_coeff_eq_val_of_lt _ h, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      exact (MvPolynomial.aeval_natDegree_le _ (a1 ⟨i, h⟩).totalDegree_le _
        (Fin.cases (by simp) fun l => by simpa using hτ l)).trans_eq (mul_one _)
    · rw [ofFn_coeff_eq_zero_of_ge _ h]
      split_ifs <;> simp
  have it : ∀ x : V, IsIntegral (MvPolynomial (Fin e) ℂ) (x.1 / j (.X 0) ^ k) := fun x =>
    (wd x.1 x.2).imp fun _ h => ⟨h.1, h.2.1⟩
  refine rank_le fun s hs => (Fintype.card_coe s).ge.trans (w690218 (fun l : s => l.1.1 / j (.X 0) ^ k) ?_ (fun l => it l.1)
    (fun c => ?_) fun r hr => ?_)
  · simp only [div_eq_mul_inv]
    exact (hs.map' V.subtype V.ker_subtype).map' (LinearMap.mulRight ℂ (j (.X 0) ^ k)⁻¹)
      (LinearMap.ker_eq_bot.2 (mul_left_injective₀ (inv_ne_zero (pow_ne_zero _ x0))))
  · simpa only [Finset.sum_div, smul_div_assoc] using wd _ (V.sum_mem fun (l : s) (_ : l ∈ Finset.univ) => V.smul_mem (c l) l.1.2)
  obtain ⟨a, a0, a1⟩ := hE (fun i => (r i).1.1 / j (.X 0) ^ k) fun i => (hV _ (r i).1.2).2
  have h1 := transcendental_iff.1 (transcendental_iff.2 tr).integralClosure
    (∑ i, (β (a i)).map (algebraMap _ _) * C ⟨_, it (r i).1⟩) (by
      rw [map_sum, ← a1]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_map_algebraMap, w704652, aeval_C]; rfl)
  refine a0 (funext fun i => (map_eq_zero_iff _ hj).1 ((w704652 _).symm.trans ?_))
  rw [show β (a i) = 0 from Polynomial.ext fun n => Fintype.linearIndependent_iff.1 hr (fun i => (β (a i)).coeff n) (by
    have := congrArg (fun q => (integralClosure _ F).val (q.coeff n)) h1
    simpa [Algebra.smul_def] using this) i, map_zero]

end w581521.E
