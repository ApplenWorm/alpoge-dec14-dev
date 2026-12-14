import P.M55674

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610.v855993
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k σ Ω : Type} [Field k] [Fintype σ] [Field Ω] [Algebra k Ω]

def w396367 (c : σ → k) (β : MvPolynomial σ k) : MvPolynomial σ k := ∑ i, C (c i) * pderiv i β
def v532100 (s : σ → Ω) (c : σ → k) (δ : Ω) : σ → Ω := fun i => s i - δ * algebraMap k Ω (c i)

theorem w836126 {R L : Type} [CommRing R] [Algebra k R] [Field L] [Algebra k L] [CharZero L] (ψ : R →ₐ[k] L)
    (δ : R →ₗ[k] L) (hδ : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a) (hk : ∀ a, ψ a = 0 → δ a = 0) (U : Set R)
    (hU : ∀ u ∈ U, δ u = 0) {z : R} (hz : IsAlgebraic (Algebra.adjoin k (ψ '' U)) (ψ z)) : δ z = 0 := by
  have h1 : δ 1 = 0 := by simpa using hδ 1 1
  have hA : ∀ a ∈ Algebra.adjoin k U, δ a = 0 := fun a ha => by
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact hU x hx
    | algebraMap x => rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
    | add _ _ _ _ h h' => rw [map_add, h, h', add_zero]
    | mul _ _ _ _ h h' => rw [hδ, h, h', mul_zero, mul_zero, add_zero]
  let f : Algebra.adjoin k U →+* L := ψ.toRingHom.comp (algebraMap _ R)
  have hf : ∀ p : Polynomial (Algebra.adjoin k U), ψ (Polynomial.aeval z p) = (p.map f).eval (ψ z) := fun p => by
    rw [← Polynomial.eval₂_eq_eval_map]
    exact Polynomial.hom_eval₂ p _ ψ.toRingHom z
  have hp : ∀ p : Polynomial (Algebra.adjoin k U), δ (Polynomial.aeval z p) = ψ (Polynomial.aeval z p.derivative) * δ z := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simpa using hA a a.2
    | add p q hp hq => simp only [map_add, hp, hq, add_mul]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul, hδ, ih, Polynomial.derivative_mul (g := Polynomial.X)]
      simp only [map_add, map_mul, Polynomial.aeval_X, Polynomial.derivative_X, map_one]
      ring
  have key : ∀ (n : ℕ) (p : Polynomial (Algebra.adjoin k U)), (p.map f).natDegree < n → p.map f ≠ 0 →
      (p.map f).eval (ψ z) = 0 → δ z = 0 := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro p h1 h2 h3
      have h4 : (p.map f).natDegree ≠ 0 := fun h => by
        rw [Polynomial.eq_C_of_natDegree_eq_zero h] at h2 h3
        exact h2 (by rw [← Polynomial.eval_C (a := (p.map f).coeff 0) (x := ψ z), h3, map_zero])
      refine (mul_eq_zero.1 ((hp p).symm.trans (hk _ ((hf p).trans h3)))).elim (fun h => ?_) id
      refine ih p.derivative ?_ ?_ ((hf _).symm.trans h) <;> rw [← Polynomial.derivative_map]
      · have := Polynomial.natDegree_derivative_lt h4
        omega
      · exact fun h => h4 (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)
  obtain ⟨q, hq, hq'⟩ := hz
  obtain ⟨p, hp⟩ := (Polynomial.mem_lifts (f := f) (q.map (algebraMap _ L))).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨a, ha, e⟩ : (q.coeff i).1 ∈ (Algebra.adjoin k U).map ψ := (AlgHom.map_adjoin ψ U).ge (q.coeff i).2
      rw [Polynomial.coeff_map]
      exact ⟨⟨a, ha⟩, e⟩)
  refine key _ p (Nat.lt_succ_self _) ?_ ?_ <;> rw [hp]
  · exact (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hq
  · rwa [Polynomial.eval_map_algebraMap]


theorem w234078 {W : Type} [AddCommGroup W] [Module k W] (L : W →ₗ[k] W) (U : Submodule k W) (hU : ∀ x ∈ U, L x ∈ U)
    {μ : k} {a b : W} (ha : L a = μ • a) (hb : b ∈ Submodule.span k {x | ∃ ν, ν ≠ μ ∧ L x = ν • x}) (h : a + b ∈ U) :
    a ∈ U := by
  have h1 : ∀ ν x, L x = ν • x → U.mkQ x ∈ Module.End.eigenspace (U.mapQ U L hU) ν := fun ν x hx =>
    Module.End.mem_eigenspace_iff.2 (by rw [← map_smul, ← hx]; rfl)
  have h2 : U.mkQ b ∈ ⨆ (ν) (_ : ν ≠ μ), Module.End.eigenspace (U.mapQ U L hU) ν :=
    (Submodule.span_le (p := Submodule.comap U.mkQ (⨆ (ν) (_ : ν ≠ μ), Module.End.eigenspace (U.mapQ U L hU) ν))).2 (by
      rintro x ⟨ν, hν, hx⟩
      exact Submodule.mem_comap.2 (Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν (h1 ν x hx)))) hb
  have h3 : U.mkQ a + U.mkQ b = 0 := (Submodule.Quotient.mk_eq_zero U).2 h
  exact (Submodule.Quotient.mk_eq_zero U).1 (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep _ μ) (U.mkQ a)
    (h1 μ a ha) (by rw [eq_neg_of_add_eq_zero_left h3]; exact neg_mem h2))


omit [Fintype σ] in
theorem w039295 (I : Ideal (MvPolynomial σ k)) (P : MvPolynomial σ k) :
    aeval (fun i => Ideal.Quotient.mk I (X i)) P = Ideal.Quotient.mk I P :=
  (comp_aeval_apply X (Ideal.Quotient.mkₐ k I) P).symm.trans (by simp)

theorem w930390 {I : Ideal (MvPolynomial σ k)} [I.IsPrime] (h : I ≠ ⊥) :
    Algebra.trdeg k (MvPolynomial σ k ⧸ I) < Fintype.card σ := by
  by_contra hc
  haveI : FaithfulSMul k (MvPolynomial σ k ⧸ I) := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range fun i => Ideal.Quotient.mk I (X i)))
      (MvPolynomial σ k ⧸ I) := ⟨fun z => by
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range fun i => Ideal.Quotient.mk I (X i)))
      ⟨_, by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, w039295 I P⟩⟩⟩
  have := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k (fun i => Ideal.Quotient.mk I (X i))
    (by rw [Cardinal.mk_fintype]; exact not_lt.1 hc)
  exact h (eq_bot_iff.2 fun P hP =>
    this.1.eq_zero_of_aeval_eq_zero P ((w039295 I P).trans (Ideal.Quotient.eq_zero_iff_mem.2 hP)))

theorem w881130 {s : σ → Ω} {β : MvPolynomial σ k} (hβ : β ≠ 0) (h : aeval s β = 0) :
    v159054 k (Set.range s) + 1 ≤ Fintype.card σ := by
  haveI : (w001567 k s).IsPrime := RingHom.ker_isPrime _
  rw [D.w911380]
  exact Cardinal.add_one_le_of_lt (w930390 fun e => hβ (e.le h))

theorem w693862 (s : σ → Ω) (h : v159054 k (Set.range s) + 1 = Fintype.card σ) :
    ∃ β, Prime β ∧ w001567 k s = Ideal.span {β} := by
  haveI hP : (w001567 k s).IsPrime := RingHom.ker_isPrime _
  rw [D.w911380] at h
  have h0 : w001567 k s ≠ ⊥ := fun e => by
    have := (AlgEquiv.trdeg_eq ((Ideal.quotientEquivAlgOfEq k e).trans (AlgEquiv.quotientBot k _)))
    rw [this, trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fintype] at h
    exact absurd (by exact_mod_cast h : Fintype.card σ + 1 = Fintype.card σ) (by omega)
  obtain ⟨β, hβ, hp⟩ := hP.exists_mem_prime_of_ne_bot h0
  have hle := (Ideal.span_singleton_le_iff_mem _).2 hβ
  refine ⟨β, hp, le_antisymm (fun γ hγ => by_contra fun hn => ?_) hle⟩
  haveI := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  haveI : FaithfulSMul k (MvPolynomial σ k ⧸ w001567 k s) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k (MvPolynomial σ k ⧸ w001567 k s)
  choose x hx using fun a : t => Ideal.Quotient.factor_surjective hle a.1
  have e : ⇑(Ideal.Quotient.factorₐ k hle) ∘ x = Subtype.val := funext hx
  have h1 : AlgebraicIndependent k x := .of_comp (Ideal.Quotient.factorₐ k hle) (e ▸ ht.1)
  have h2 := ((h1.option_iff_transcendental (Ideal.Quotient.mk _ γ)).2 fun ha => by
    obtain ⟨⟨r, hr⟩, hr0, w, hw⟩ := ha.exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 hn))
    obtain ⟨Q, rfl⟩ : r ∈ (aeval x : _ →ₐ[k] _).range := Algebra.adjoin_range_eq_range_aeval k x ▸ hr
    have h3 := congrArg (Ideal.Quotient.factorₐ k hle) (show aeval x Q = _ from hw)
    rw [map_mul, show Ideal.Quotient.factorₐ k hle (Ideal.Quotient.mk _ γ) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 hγ,
      zero_mul, comp_aeval_apply] at h3
    exact hr0 (Subtype.ext (by simp [ht.1.eq_zero_of_aeval_eq_zero Q (e ▸ h3)]))).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, ht.cardinalMk_eq_trdeg, h] at h2
  exact h2.not_gt (w930390 (mt Ideal.span_singleton_eq_bot.1 hp.ne_zero))


theorem w852455 (s : σ → Ω) {β : MvPolynomial σ k} (hβ : β ≠ 0) (h : w001567 k s = Ideal.span {β}) :
    v159054 k (Set.range s) + 1 = Fintype.card σ := by
  classical
  haveI : (w001567 k s).IsPrime := RingHom.ker_isPrime _
  have h0 : aeval s β = 0 := h.ge (Ideal.mem_span_singleton_self β)
  refine le_antisymm (w881130 hβ h0) ?_
  obtain ⟨i, hi⟩ : ∃ i, degreeOf i β ≠ 0 := by
    by_contra hc
    have e := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff σ β).2 fun m hm i =>
      Nat.le_zero.1 ((monomial_le_degreeOf i hm).trans (not_not.1 fun h => hc ⟨i, h⟩).le))
    rw [e, aeval_C, map_eq_zero] at h0
    exact hβ (by rw [e, h0, map_zero])
  have h1 : AlgebraicIndependent k fun j : {j // j ≠ i} => Ideal.Quotient.mk (w001567 k s) (X j.1) :=
    algebraicIndependent_iff.2 fun Q hQ => by_contra fun w307765 => by
      have h2 := (w039295 (w001567 k s) (rename Subtype.val Q)).symm.trans ((aeval_rename _ _ _).trans hQ)
      rw [Ideal.Quotient.eq_zero_iff_mem, h, Ideal.mem_span_singleton] at h2
      obtain ⟨w, hw⟩ := h2
      have h3 : β * w ≠ 0 := fun h' =>
        w307765 (rename_injective _ Subtype.val_injective ((hw.trans h').trans (map_zero _).symm))
      have h4 := degreeOf_mul_eq (n := i) hβ (right_ne_zero_of_mul h3)
      obtain ⟨j, -, hj⟩ := mem_vars_rename Subtype.val Q (j := i) (mem_vars_iff_degreeOf_ne_zero.2 (by rw [hw]; omega))
      exact j.2 hj
  have := h1.cardinalMk_le_trdeg
  rw [D.w911380, ← Fintype.card_congr (Equiv.optionSubtypeNe i), Fintype.card_option, Nat.cast_add_one,
    ← Cardinal.mk_fintype]
  exact add_le_add_left this 1


theorem w518041 [Infinite k] [DecidableEq σ] {β : MvPolynomial σ k} (hβ : β ≠ 0) :
    ∃ c : Matrix σ σ k, c.det ≠ 0 ∧ ∀ i, eval (c i) β ≠ 0 := by
  have h : (Matrix.mvPolynomialX σ σ k).det * ∏ i, rename (Prod.mk i) β ≠ 0 :=
    mul_ne_zero (Matrix.det_mvPolynomialX_ne_zero σ k) (Finset.prod_ne_zero_iff.2 fun i _ h =>
      hβ (rename_injective _ (Prod.mk_right_injective i) (h.trans (map_zero _).symm)))
  obtain ⟨x, hx⟩ := not_forall.1 fun h' => h (MvPolynomial.funext h')
  rw [map_mul, map_zero, map_prod, Matrix.eval_det_mvPolynomialX] at hx
  refine ⟨_, left_ne_zero_of_mul hx, fun i => ?_⟩
  have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (Finset.mem_univ i)
  rwa [eval_rename] at this


open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w908337 {k K : Type} [Field k] [Field K] [Algebra k K] {s : Set K} {x : K}
    (h : IsAlgebraic (Algebra.adjoin k s) x) : IsIntegral (adjoin k s) x :=
  (h.extendScalars (IsFractionRing.injective (Algebra.adjoin k s) (adjoin k s))).isIntegral

theorem w024587 {k K : Type} [Field k] [Field K] [Algebra k K] {s t : Set K} (h : s ⊆ adjoin k t)
    (h' : ∀ x ∈ t, IsIntegral (Algebra.adjoin k s) x) : v159054 k s = v159054 k t := by
  haveI := isAlgebraic_adjoin (K := adjoin k s) (S := t) fun x hx => w908337 (h' x hx).isAlgebraic
  haveI : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) t) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have := trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) t)
  rw [trdeg_eq_zero (R := adjoin k s), add_zero] at this
  rw [v159054, v159054, this, show adjoin k t = (adjoin (adjoin k s) t).restrictScalars k by
    rw [adjoin_adjoin_left, adjoin_union, sup_eq_right.2 (adjoin_le_iff.2 h)]]
  rfl

def v023688 {A : Type} [CommRing A] [Algebra k A] (s : σ → A) (c : σ → k) : MvPolynomial σ k →ₐ[k] Polynomial A :=
  aeval fun i => Polynomial.C (s i) + Polynomial.C (algebraMap k A (c i)) * Polynomial.X

theorem w788577 (c : σ → k) (P Q : MvPolynomial σ k) : w396367 c (P * Q) = P * w396367 c Q + Q * w396367 c P := by
  simp only [w396367, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem w322507 {A : Type} [CommRing A] [Algebra k A] (s : σ → A) (c : σ → k) (P : MvPolynomial σ k) :
    (v023688 s c P).derivative = v023688 s c (w396367 c P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp [v023688, w396367]
  | add P Q hP hQ => simp only [map_add, hP, hQ, w396367, mul_add, Finset.sum_add_distrib]
  | mul_X P j hP =>
    have : w396367 c (X j) = C (c j) := by simp [w396367, Pi.single_apply]
    rw [w788577, map_mul, Polynomial.derivative_mul, hP, this, map_add, map_mul, map_mul, add_comm, mul_comm (v023688 s c (X j))]
    simp [v023688]

omit [Fintype σ] in
theorem w249703 {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (s : σ → A) (c : σ → k) (x : B) (P : MvPolynomial σ k) :
    Polynomial.aeval x (v023688 s c P) = aeval (fun i => algebraMap A B (s i) + algebraMap k B (c i) * x) P :=
  (comp_aeval_apply _ ((Polynomial.aeval x : Polynomial A →ₐ[A] B).restrictScalars k) P).trans
    (by simp [← IsScalarTower.algebraMap_apply])

theorem w734810 {A : Type} [CommRing A] [Algebra k A] (s : σ → A) (c : σ → k) {P : MvPolynomial σ k} {m : ℕ}
    (h : P.IsHomogeneous m) : (v023688 s c P).natDegree ≤ m ∧ (v023688 s c P).coeff m = algebraMap k A (eval c P) := by
  classical
  let T := fun (P : MvPolynomial σ k) (m : ℕ) => (v023688 s c P).natDegree ≤ m ∧ (v023688 s c P).coeff m = algebraMap k A (eval c P)
  have h1 : ∀ {P m Q n}, T P m → T Q n → T (P * Q) (m + n) := fun h h' =>
    ⟨by rw [map_mul]; exact Polynomial.natDegree_mul_le_of_le h.1 h'.1, by
      rw [map_mul, Polynomial.coeff_mul_add_eq_of_natDegree_le h.1 h'.1, h.2, h'.2, map_mul, map_mul]⟩
  have h2 : ∀ a, T (C a) 0 := fun a => by simp [T, v023688]
  have h3 : ∀ i n, T (X i ^ n) n := fun i n => by
    induction n with
    | zero => exact h2 1
    | succ n ih =>
      rw [pow_succ]
      refine h1 ih ⟨?_, by simp [v023688]⟩
      rw [v023688, aeval_X, add_comm]
      exact Polynomial.natDegree_linear_le
  have h4 : ∀ (α : σ →₀ ℕ) (t : Finset σ), T (∏ i ∈ t, X i ^ α i) (∑ i ∈ t, α i) := fun α t => by
    induction t using Finset.induction_on with
    | empty => exact h2 1
    | insert i t hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi]; exact h1 (h3 i _) ih
  rw [P.as_sum]
  refine Finset.sum_induction _ (T · m) (fun a b ha hb => ⟨?_, ?_⟩) (by simp [T]) fun α hα => ?_
  · rw [map_add]; exact Polynomial.natDegree_add_le_of_degree_le ha.1 hb.1
  · rw [map_add, Polynomial.coeff_add, ha.2, hb.2, map_add, map_add]
  · have := h1 (h2 (P.coeff α)) (h4 α α.support)
    rw [zero_add, ← h.degree_eq_sum_deg_support hα] at this
    rw [monomial_eq]
    exact this

theorem w768951 {A K L : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Field K] [Algebra A K] [IsFractionRing A K]
    [CharZero K] [Field L] [Algebra K L] [Algebra A L] [IsScalarTower A K L] {θ z : L} (hθ : IsIntegral A θ)
    (hz : z ∈ K⟮θ⟯) (hi : IsIntegral A z) {h : Polynomial A} (h0 : Polynomial.aeval θ h = 0) :
    Polynomial.aeval θ h.derivative * z ∈ Algebra.adjoin A {θ} := by
  haveI := adjoin.finiteDimensional (hθ.tower_top (A := K))
  haveI : FaithfulSMul A L := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    rw [IsScalarTower.algebraMap_eq A K L]; exact (algebraMap K L).injective.comp (IsFractionRing.injective A K))
  have w573381 := fun x : K⟮θ⟯ => (isIntegral_algHom_iff (K⟮θ⟯.val.restrictScalars A) Subtype.val_injective (x := x)).1
  have h1 : (⟨z, hz⟩ : K⟮θ⟯) ∈ (Algebra.traceForm K K⟮θ⟯).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin A {AdjoinSimple.gen K θ})) := fun y hy =>
    Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace ((w573381 ⟨z, hz⟩ hi).mul
      (adjoin_le_integralClosure (w573381 (AdjoinSimple.gen K θ) hθ) hy))))
  rw [traceForm_dualSubmodule_adjoin A K (x := AdjoinSimple.gen K θ)
    (adjoin.powerBasis (hθ.tower_top (A := K))).adjoin_gen_eq_top (w573381 (AdjoinSimple.gen K θ) hθ), Submodule.mem_smul_pointwise_iff_exists] at h1
  obtain ⟨b, hb, e⟩ := h1
  have h2 : (b : L) ∈ Algebra.adjoin A {θ} := by
    have := Subalgebra.mem_map.2 ⟨b, hb, (rfl : K⟮θ⟯.val.restrictScalars A b = _)⟩
    rwa [AlgHom.map_adjoin_singleton] at this
  rw [inv_smul_eq_iff₀ ((Algebra.IsSeparable.isSeparable K _).aeval_derivative_ne_zero (minpoly.aeval _ _))] at e
  have h3 := congrArg K⟮θ⟯.val e
  rw [smul_eq_mul, map_mul, ← Polynomial.aeval_algHom_apply, minpoly_gen,
    minpoly.isIntegrallyClosed_eq_field_fractions' K hθ, Polynomial.derivative_map, Polynomial.aeval_map_algebraMap] at h3
  obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd hθ h0
  rw [Polynomial.derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero, mul_right_comm]
  exact mul_mem ((show (b : L) = _ * z from h3) ▸ h2) (Polynomial.aeval_mem_adjoin_singleton _ _)

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem w501570 [CharZero k] (s : σ → Ω) {β : MvPolynomial σ k} (hβ : β ≠ 0) (h : w001567 k s = Ideal.span {β}) {z : Ω}
    (hz : z ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) z) {c : σ → k}
    (hc : eval c (homogeneousComponent β.totalDegree β) ≠ 0) {a : σ} (ha : c a ≠ 0) :
    aeval s (w396367 c β) * z ∈ Algebra.adjoin k (Set.range s) := by
  classical
  obtain ⟨θ, hθ, w425588⟩ : ∃ θ ∈ Algebra.adjoin k (Set.range s), s a - algebraMap k Ω (c a) * θ = 0 := ⟨(c a)⁻¹ • s a,
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _, by
      rw [← Algebra.smul_def, smul_inv_smul₀ ha, sub_self]⟩
  obtain ⟨u, hu⟩ : ∃ u : {j // j ≠ a} → Ω, ∀ j, u j = s j - algebraMap k Ω (c j) * θ := ⟨_, fun _ => rfl⟩
  have hle : Algebra.adjoin k (Set.range u) ≤ Algebra.adjoin k (Set.range s) := Algebra.adjoin_le (by
    rintro _ ⟨j, rfl⟩
    rw [hu]
    exact sub_mem (Algebra.subset_adjoin ⟨j, rfl⟩) (mul_mem (Subalgebra.algebraMap_mem _ _) hθ))
  obtain ⟨u', hu'⟩ : ∃ u' : σ → Algebra.adjoin k (Set.range u),
      ∀ j, algebraMap _ Ω (u' j) + algebraMap k Ω (c j) * θ = s j := ⟨fun j => ⟨s j - algebraMap k Ω (c j) * θ, by
    by_cases hj : j = a
    · rw [hj, w425588]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨⟨j, hj⟩, hu _⟩⟩, fun j => sub_add_cancel _ _⟩
  have w000881 : ∀ P, Polynomial.aeval θ (v023688 u' c P) = aeval s P := fun P => by simp only [w249703, hu']
  have h0 := (w000881 β).trans (h.ge (Ideal.mem_span_singleton_self β))
  have hint : IsIntegral (Algebra.adjoin k (Set.range u)) θ := by
    have h1 := fun j => w734810 u' c (homogeneousComponent_isHomogeneous j β)
    have h2 : v023688 u' c β = ∑ j ∈ Finset.range (β.totalDegree + 1), v023688 u' c (homogeneousComponent j β) := by
      rw [← map_sum, sum_homogeneousComponent]
    refine ⟨Polynomial.C (algebraMap k _ (eval c (homogeneousComponent β.totalDegree β))⁻¹) * v023688 u' c β,
      Polynomial.monic_of_natDegree_le_of_coeff_eq_one β.totalDegree ((Polynomial.natDegree_C_mul_le _ _).trans ?_) ?_,
      by rw [← Polynomial.aeval_def, map_mul, h0, mul_zero]⟩
    · rw [h2]
      exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj =>
        (h1 j).1.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    · rw [Polynomial.coeff_C_mul, h2, Polynomial.finset_sum_coeff, Finset.sum_range_succ, (h1 _).2, Finset.sum_eq_zero
        fun j hj => Polynomial.coeff_eq_zero_of_natDegree_lt ((h1 j).1.trans_lt (Finset.mem_range.1 hj)), zero_add,
        ← map_mul, inv_mul_cancel₀ hc, map_one]
  have h3 : ∀ x ∈ Algebra.adjoin k (Set.range s), IsIntegral (Algebra.adjoin k (Set.range u)) x := fun x hx => by
    rw [Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨P, rfl⟩ := hx
    exact adjoin_le_integralClosure hint ((show _ = aeval s P from w000881 P) ▸ Polynomial.aeval_mem_adjoin_singleton _ _)
  have h4 : AlgebraicIndependent k u := algebraicIndependent_iff.2 fun Q hQ => by_contra fun w307765 => by
    have := w881130 w307765 hQ
    rw [w024587 (t := Set.range s) (fun x hx => algebra_adjoin_le_adjoin _ _ (hle (Algebra.subset_adjoin hx)))
      (fun x hx => h3 x (Algebra.subset_adjoin hx)), w852455 s hβ h,
      ← Fintype.card_congr (Equiv.optionSubtypeNe a), Fintype.card_option, Nat.cast_le] at this
    omega
  haveI : IsIntegrallyClosed (Algebra.adjoin k (Set.range u)) := .of_equiv h4.aevalEquiv.toRingEquiv
  haveI : CharZero (adjoin k (Set.range u)) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have h5 : adjoin k (Set.range s) ≤ (adjoin (adjoin k (Set.range u)) {θ}).restrictScalars k := adjoin_le_iff.2 (by
    rintro _ ⟨j, rfl⟩
    rw [← hu' j]
    exact add_mem ((adjoin (adjoin k (Set.range u)) {θ}).algebraMap_mem (algebraMap _ (adjoin k (Set.range u)) (u' j)))
      (mul_mem (IntermediateField.algebraMap_mem _ _) (mem_adjoin_simple_self (adjoin k (Set.range u)) θ)))
  have w911673 := w768951 hint (h5 hz) ((D.w466619 _ _).2 fun O hO => (D.w466619 _ _).1 hi O fun x hx =>
    (D.w466619 _ _).1 (h3 x hx) O hO) h0
  rw [w322507, w000881] at w911673
  generalize aeval s (w396367 c β) * z = w at w911673
  induction w911673 using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ hθ
  | algebraMap x => exact hle x.2
  | add _ _ _ _ h h' => exact add_mem h h'
  | mul _ _ _ _ h h' => exact mul_mem h h'

theorem v966035 [CharZero k] (s : σ → Ω) {β : MvPolynomial σ k} (hβ : β ≠ 0) (h : w001567 k s = Ideal.span {β}) {z : Ω}
    (hz : z ∈ adjoin k (Set.range s)) (hi : IsIntegral (Algebra.adjoin k (Set.range s)) z) (i : σ) :
    ∃ P : MvPolynomial σ k, aeval s P = aeval s (pderiv i β) * z := by
  classical
  have h0 : homogeneousComponent β.totalDegree β ≠ 0 := fun e => by
    obtain ⟨m, hm, e'⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 hβ) fun m : σ →₀ ℕ => m.sum fun _ e => e
    have := coeff_homogeneousComponent β.totalDegree β m
    rw [e, if_pos (show m.degree = β.totalDegree from e'.symm)] at this
    exact mem_support_iff.1 hm this.symm
  obtain ⟨c, hc, hc'⟩ := w518041 h0
  have h1 : ∀ a', ∑ l, c⁻¹ i l * c l a' = if i = a' then 1 else 0 := fun a' =>
    congrFun (congrFun (Matrix.nonsing_inv_mul c hc.isUnit) i) a'
  have h2 : pderiv i β = ∑ l, c⁻¹ i l • w396367 (c l) β := by
    simp only [w396367, C_mul', Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, h1]
  change _ ∈ (aeval s : _ →ₐ[k] Ω).range
  rw [← Algebra.adjoin_range_eq_range_aeval, h2, map_sum, Finset.sum_mul]
  refine sum_mem fun l _ => ?_
  rw [map_smul, smul_mul_assoc]
  obtain ⟨a, ha⟩ := not_forall.1 fun h' => hc (Matrix.det_eq_zero_of_row_eq_zero l h')
  exact Subalgebra.smul_mem _ (w501570 s hβ h hz hi (hc' l) ha) _


omit [Fintype σ] in
theorem w571804 {β : MvPolynomial σ k} {i : σ} (h : pderiv i β ≠ 0) : (pderiv i β).totalDegree < β.totalDegree := by
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h) fun m : σ →₀ ℕ => m.sum fun _ e => e
  rw [mem_support_iff, coeff_pderiv] at hm
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  rw [totalDegree, e]
  omega

theorem w006135 [CharZero k] {β : MvPolynomial σ k} (hβ : Prime β) : ∃ i, ¬ β ∣ pderiv i β := by
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ β.support, ∃ i, m i ≠ 0 := by
    by_contra hc
    have e := totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff σ β).2 (by simpa using hc))
    refine hβ.not_unit (e ▸ (Ne.isUnit fun h => hβ.ne_zero ?_).map C)
    rw [e, h, map_zero]
  have h0 : pderiv i β ≠ 0 := fun h => by
    have := coeff_pderiv (i := i) β (m - Finsupp.single i 1)
    rw [h, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero hi))] at this
    exact mul_ne_zero (mem_support_iff.1 hm) (Nat.cast_add_one_ne_zero _) this.symm
  exact ⟨i, fun h => (totalDegree_le_of_dvd_of_isDomain h h0).not_gt (w571804 h0)⟩


theorem w044781 {A : Type} [CommRing A] [Algebra k A] {P : MvPolynomial σ k} {m : ℕ} (h : P.IsHomogeneous m) (c : A)
    (x : σ → A) : aeval (fun i => c * x i) P = c ^ m * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have e : ∑ i, α i = m := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h (mem_support_iff.1 hα)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring

omit [Fintype σ] in
theorem w061153 (P : MvPolynomial σ k) : aeval (fun i => Polynomial.C (X i : MvPolynomial σ k)) P = Polynomial.C P :=
  (comp_aeval_apply X (Polynomial.CAlgHom : MvPolynomial σ k →ₐ[k] _) P).symm.trans (by simp)

theorem w179873 (P : MvPolynomial σ k) (j : ℕ) :
    (aeval (fun i => Polynomial.X * Polynomial.C (X i : MvPolynomial σ k)) P).coeff j = homogeneousComponent j P := by
  rw [← sum_homogeneousComponent P, map_sum, map_sum, Polynomial.finset_sum_coeff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [w044781 (homogeneousComponent_isHomogeneous i P), w061153, mul_comm, Polynomial.coeff_C_mul_X_pow,
    homogeneousComponent_of_mem (homogeneousComponent_mem i P)]

theorem w221008 {G : MvPolynomial σ k} {e : ℕ} (hG : G.IsHomogeneous e) (h0 : G ≠ 0) (he : 0 < e) :
    ∃ (β : MvPolynomial σ k) (m N : ℕ), 0 < m ∧ β.IsHomogeneous m ∧ Squarefree β ∧ G ∣ β ^ N := by
  classical
  letI : StrongNormalizationMonoid (MvPolynomial σ k) := UniqueFactorizationMonoid.normalizationMonoid
  obtain ⟨N, hN⟩ := UniqueFactorizationMonoid.exists_dvd_radical_self_pow h0
  obtain ⟨γ, hγ⟩ := UniqueFactorizationMonoid.radical_dvd_self (a := G)
  have hs := UniqueFactorizationMonoid.squarefree_radical (a := G)
  generalize UniqueFactorizationMonoid.radical G = β at hN hγ hs
  have h1 := w044781 hG (Polynomial.X : Polynomial (MvPolynomial σ k)) fun i => Polynomial.C (X i)
  rw [w061153] at h1
  nth_rewrite 1 [hγ] at h1
  rw [map_mul] at h1
  have h2 := w179873 β
  generalize aeval (fun i => Polynomial.X * Polynomial.C (X i : MvPolynomial σ k)) β = p at h1 h2
  generalize aeval (fun i => Polynomial.X * Polynomial.C (X i : MvPolynomial σ k)) γ = q at h1
  rw [mul_comm _ (Polynomial.C G), Polynomial.C_mul_X_pow_eq_monomial] at h1
  have h3 : p * q ≠ 0 := by simpa [h1] using h0
  have h4 := Polynomial.natDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3)
  have h5 := Polynomial.natTrailingDegree_mul (left_ne_zero_of_mul h3) (right_ne_zero_of_mul h3)
  rw [h1] at h4 h5
  rw [Polynomial.natDegree_monomial_eq _ h0] at h4
  rw [Polynomial.natTrailingDegree_monomial h0] at h5
  have w911673 := p.natTrailingDegree_le_natDegree
  have h7 := q.natTrailingDegree_le_natDegree
  have hβ : β.IsHomogeneous p.natDegree := by
    rw [← sum_homogeneousComponent β]
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    rcases lt_trichotomy j p.natDegree with hj | rfl | hj
    · rw [← h2, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega)]
      exact isHomogeneous_zero _ _ _
    · exact homogeneousComponent_isHomogeneous _ _
    · rw [← h2, Polynomial.coeff_eq_zero_of_natDegree_lt hj]
      exact isHomogeneous_zero _ _ _
  refine ⟨β, _, N, Nat.pos_of_ne_zero fun h => ?_, hβ, hs, hN⟩
  have := (totalDegree_le_of_dvd_of_isDomain hN (pow_ne_zero N hs.ne_zero)).trans (hβ.pow N).totalDegree_le
  rw [hG.totalDegree h0, h] at this
  omega


theorem w860632 [CharZero k] {β : MvPolynomial σ k} {m : ℕ} (hβ : β.IsHomogeneous m) (hsq : Squarefree β) {c : σ → k}
    (hc : eval c β ≠ 0) {s : σ → Ω} {μ : Ω} (hs : AlgebraicIndependent k fun i => s i + algebraMap k Ω (c i) * μ)
    (h : aeval s β = 0) (h' : aeval s (w396367 c β) = 0) : False := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have key : ∀ F : IntermediateField k Ω, (∀ i, s i ∈ F) → (Fintype.card σ : Cardinal) ≤ Algebra.trdeg k F + 1 := by
    intro F hF
    let B := (Polynomial.aeval μ : Polynomial F →ₐ[F] Ω).range
    haveI : FaithfulSMul F B := (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
    have h1 := trdeg_le_of_surjective _ (Polynomial.aeval μ : Polynomial F →ₐ[F] Ω).rangeRestrict_surjective
    have h2 := (AlgebraicIndependent.of_comp (x := fun i => (⟨s i + algebraMap k Ω (c i) * μ, add_mem
      (B.algebraMap_mem ⟨s i, hF i⟩) (mul_mem (B.algebraMap_mem (algebraMap k F (c i))) ⟨Polynomial.X, by simp⟩)⟩ : B))
      (B.val.restrictScalars k) hs).cardinalMk_le_trdeg
    rw [Polynomial.trdeg_of_isDomain] at h1
    rw [Cardinal.mk_fintype, ← trdeg_add_eq k F] at h2
    exact h2.trans (add_le_add_right h1 _)
  obtain ⟨p, hp, e⟩ := w693862 (k := k) s
    (le_antisymm (w881130 hsq.ne_zero h) (key _ fun i => subset_adjoin _ _ ⟨i, rfl⟩))
  obtain ⟨γ, rfl⟩ := Ideal.mem_span_singleton.1 (e.le h)
  have h1 := Ideal.mem_span_singleton.1 (e.le h')
  rw [w788577, dvd_add_right (dvd_mul_right _ _)] at h1
  rcases hp.dvd_or_dvd h1 with h1 | h1
  · exact hp.not_unit (hsq p (mul_dvd_mul_left p h1))
  have h2 := map_dvd (v023688 s c) h1
  rw [← w322507, Polynomial.dvd_derivative_iff] at h2
  have h3 := w249703 s c (0 : Ω) p
  have h4 : aeval s p = 0 := e.ge (Ideal.mem_span_singleton_self p)
  have h5 := (w734810 s c hβ).2
  rw [map_mul, Polynomial.eq_C_of_derivative_eq_zero h2, Polynomial.coeff_zero_eq_aeval_zero, h3] at h5
  simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_zero, add_zero, h4, map_zero, zero_mul,
    Polynomial.coeff_zero] at h5
  exact hc ((map_eq_zero _).1 h5.symm)

theorem v709014 [CharZero k] {β : MvPolynomial σ k} {m : ℕ} (hβ : β.IsHomogeneous m) (hsq : Squarefree β) {c : σ → k}
    (hc : eval c β ≠ 0) {s : σ → Ω} (hs : ∀ (e : ℕ) (Q : MvPolynomial σ k), Q.IsHomogeneous e → aeval s Q = 0 → Q = 0)
    (δ : Ω) (h : aeval (v532100 s c δ) β = 0) : aeval (v532100 s c δ) (w396367 c β) ≠ 0 := fun h' => by
  have hd : (w396367 c β).IsHomogeneous (m - 1) := IsHomogeneous.sum _ _ _ fun i _ => hβ.pderiv.C_mul _
  let f : Polynomial Ω →ₐ[k] FractionRing (Polynomial Ω) := IsScalarTower.toAlgHom _ _ _
  have hf : ∀ (x : σ → Ω) (Q : MvPolynomial σ k) (e : ℕ), Q.IsHomogeneous e →
      aeval (fun i => Polynomial.X * Polynomial.C (x i)) Q = Polynomial.monomial e (aeval x Q) := fun x Q e hQ => by
    rw [w044781 hQ, mul_comm, ← Polynomial.C_mul_X_pow_eq_monomial]
    exact congrArg (· * _) (comp_aeval_apply x (Polynomial.CAlgHom : Ω →ₐ[k] _) Q).symm
  refine w860632 hβ hsq hc (s := fun i => f (Polynomial.X * Polynomial.C (v532100 s c δ i)))
    (μ := f (Polynomial.X * Polynomial.C δ)) ?_ ?_ ?_
  · rw [show (fun i => f (Polynomial.X * Polynomial.C (v532100 s c δ i)) + algebraMap k _ (c i) *
      f (Polynomial.X * Polynomial.C δ)) = fun i => f (Polynomial.X * Polynomial.C (s i)) from funext fun i => by
        rw [← f.commutes, ← map_mul, ← map_add, v532100, Polynomial.algebraMap_apply, map_sub, map_mul Polynomial.C]
        congr 1
        ring]
    refine algebraicIndependent_iff.2 fun Q hQ => ?_
    rw [← comp_aeval_apply, ← sum_homogeneousComponent Q, map_sum] at hQ
    have h1 := (IsFractionRing.to_map_eq_zero_iff (K := FractionRing (Polynomial Ω))).1 hQ
    simp only [fun j => hf s _ j (homogeneousComponent_isHomogeneous j Q)] at h1
    rw [← sum_homogeneousComponent Q]
    refine Finset.sum_eq_zero fun j hj => hs j _ (homogeneousComponent_isHomogeneous j Q) ?_
    have := congrArg (fun p => Polynomial.coeff p j) h1
    simpa only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_pos hj,
      Polynomial.coeff_zero] using this
  · rw [← comp_aeval_apply, hf _ _ _ hβ, h, map_zero, map_zero]
  · rw [← comp_aeval_apply, hf _ _ _ hd, h', map_zero, map_zero]


omit [Algebra k Ω] in
theorem w326796 {O : ValuationSubring Ω} {f g : Polynomial Ω} (hf : ∀ j, f.coeff j ∈ O) (hg : ∀ j, g.coeff j ∈ O) (j : ℕ) :
    (f * g).coeff j ∈ O := by
  rw [Polynomial.coeff_mul]; exact sum_mem fun p _ => mul_mem (hf _) (hg _)

omit [Algebra k Ω] in
theorem w027267 {O : ValuationSubring Ω} {a : Ω} (ha : a ∈ O) (j : ℕ) : (Polynomial.C a).coeff j ∈ O := by
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact zero_mem _

omit [Algebra k Ω] in
theorem w270596 (O : ValuationSubring Ω) (j : ℕ) : (Polynomial.X : Polynomial Ω).coeff j ∈ O := by
  rw [Polynomial.coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

theorem w765381 (c : σ → k) (p : MvPolynomial σ k) (i : σ) : w396367 c (p * X i) = w396367 c p * X i + p * C (c i) := by
  classical
  simp only [w396367, pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, pderiv_X, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [mul_comm p]

theorem v074849 (O : ValuationSubring Ω) (hO : Over k O) (P : MvPolynomial σ k) (c : σ → k) {s : σ → Ω}
    (hs : ∀ i, s i ∈ O) : ∃ h : Polynomial Ω, (∀ j, h.coeff j ∈ O) ∧ (∀ δ, h.eval δ = aeval (v532100 s c δ) P) ∧
      (∀ δ, h.derivative.eval δ = - aeval (v532100 s c δ) (w396367 c P)) ∧
      ∀ m, P.IsHomogeneous m → h.natDegree ≤ m ∧ h.coeff m = (-1) ^ m * algebraMap k Ω (eval c P) := by
  obtain ⟨F, h0, h1⟩ : ∃ F : MvPolynomial σ k →ₐ[k] Polynomial Ω, (∀ a, F (C a) = Polynomial.C (algebraMap k Ω a)) ∧
      ∀ i, F (X i) = Polynomial.C (s i) - Polynomial.X * Polynomial.C (algebraMap k Ω (c i)) :=
    ⟨aeval _, fun a => algHom_C _ a, fun i => aeval_X _ i⟩
  have h2 : ∀ δ P, (F P).eval δ = aeval (v532100 s c δ) P := fun δ P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [h0]; simp
    | add p q hp hq => rw [map_add, map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.eval_mul, hp, h1, aeval_X, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X]; rfl
  refine ⟨F P, ?_, fun δ => h2 δ P, fun δ => ?_, fun m hm => ?_⟩
  · induction P using MvPolynomial.induction_on with
    | C a => rw [h0]; exact w027267 (hO a)
    | add p q hp hq => intro j; rw [map_add, Polynomial.coeff_add]; exact add_mem (hp j) (hq j)
    | mul_X p i hp =>
      rw [map_mul, h1]
      exact w326796 hp fun j => by
        rw [Polynomial.coeff_sub]; exact sub_mem (w027267 (hs i) j) (w326796 (w270596 O) (w027267 (hO _)) j)
  · induction P using MvPolynomial.induction_on with
    | C a => rw [h0]; simp [w396367]
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.eval_add, hp, hq, ← neg_add, ← map_add]
      simp only [w396367, map_add (pderiv _), mul_add, Finset.sum_add_distrib]
    | mul_X p i hp =>
      rw [map_mul, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul, hp, h2, h2,
        w765381, h1]
      simp
      ring
  · let G : MvPolynomial σ k → ℕ → Prop := fun P m =>
      (F P).natDegree ≤ m ∧ (F P).coeff m = (-1) ^ m * algebraMap k Ω (eval c P)
    have w586492 : ∀ a, G (C a) 0 := fun a => by simp [G, h0]
    have g1 : ∀ P Q m n, G P m → G Q n → G (P * Q) (m + n) := fun P Q m n hP hQ => by
      simp only [G, map_mul]
      exact ⟨Polynomial.natDegree_mul_le_of_le hP.1 hQ.1, by
        rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hP.1 hQ.1, hP.2, hQ.2]; ring⟩
    have g2 : ∀ i, G (X i) 1 := fun i => by
      simp only [G, h1]
      exact ⟨by compute_degree, by simp [Polynomial.coeff_C]⟩
    have w731638 : ∀ α : σ →₀ ℕ, G (monomial α 1) α.degree := fun α => by
      induction α using Finsupp.induction_linear with
      | zero => exact w586492 1
      | add α β hα hβ =>
        have := g1 _ _ _ _ hα hβ
        rwa [monomial_mul, one_mul, ← map_add] at this
      | single i n =>
        rw [← X_pow_eq_monomial, Finsupp.degree_single]
        induction n with
        | zero => exact w586492 1
        | succ n ih => rw [pow_succ]; exact g1 _ _ _ _ ih (g2 i)
    show G P m
    rw [P.as_sum]
    refine Finset.sum_induction _ (G · m) (fun P Q hP hQ => ?_) (by simp [G]) fun α hα => ?_
    · simp only [G, map_add]
      exact ⟨Polynomial.natDegree_add_le_of_degree_le hP.1 hQ.1, by rw [Polynomial.coeff_add, hP.2, hQ.2, mul_add]⟩
    · have h3 : α.degree = m := by
        by_contra h3
        exact mem_support_iff.1 hα (hm.coeff_eq_zero h3)
      have := g1 _ _ _ _ (w586492 (P.coeff α)) (w731638 α)
      rwa [C_mul_monomial, mul_one, zero_add, h3] at this


omit [Algebra k Ω] in
theorem w263279 {O : ValuationSubring Ω} {f : Polynomial Ω} (hf : ∀ j, f.coeff j ∈ O) :
    f ∈ Polynomial.lifts (algebraMap O Ω) := (Polynomial.lifts_iff_coeff_lifts f).2 fun j => ⟨⟨_, hf j⟩, rfl⟩

theorem w169853 (O : ValuationSubring Ω) (hO : Over k O) {β : MvPolynomial σ k} {m : ℕ} (hβ : β.IsHomogeneous m)
    {c : σ → k} (hc : eval c β ≠ 0) {s : σ → Ω} (hs : ∀ i, s i ∈ O) : ∃ h : Polynomial Ω, h.Monic ∧ h.natDegree = m ∧
      h ∈ Polynomial.lifts (algebraMap O Ω) ∧ (∀ δ, O.valuation (h.eval δ) = O.valuation (aeval (v532100 s c δ) β)) ∧
      (∀ δ, O.valuation (h.derivative.eval δ) = O.valuation (aeval (v532100 s c δ) (w396367 c β))) ∧
      (∀ δ, h.eval δ = 0 ↔ aeval (v532100 s c δ) β = 0) ∧ ∀ δ, h.eval δ = 0 → δ ∈ O := by
  obtain ⟨h, h1, h2, h3, h4⟩ := v074849 O hO β c hs
  obtain ⟨h4, h5⟩ := h4 m hβ
  have w911673 : h.coeff m = algebraMap k Ω ((-1) ^ m * eval c β) := by rw [h5]; simp
  have h7 : h.coeff m ≠ 0 := by rw [w911673]; simpa using hc
  have w376869 : (h.coeff m)⁻¹ ∈ O := by rw [w911673, ← map_inv₀]; exact hO _
  have w004267 : O.valuation (h.coeff m)⁻¹ = 1 := le_antisymm ((O.valuation_le_one_iff _).2 w376869) (by
    rw [map_inv₀, one_le_inv₀ ((Valuation.pos_iff _).2 h7)]; exact (O.valuation_le_one_iff _).2 (h1 m))
  obtain rfl : h.natDegree = m := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero h4 h7
  have a1 : (Polynomial.C (h.coeff h.natDegree)⁻¹ * h).Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ h7)
  have a2 := w263279 (w326796 (w027267 w376869) h1)
  refine ⟨_, a1, Polynomial.natDegree_C_mul (inv_ne_zero h7), a2, fun δ => ?_, fun δ => ?_, fun δ => ?_, fun δ hδ => ?_⟩
  · rw [Polynomial.eval_C_mul, map_mul, w004267, one_mul, h2]
  · rw [Polynomial.derivative_C_mul, Polynomial.eval_C_mul, map_mul, w004267, one_mul, h3, Valuation.map_neg]
  · rw [Polynomial.eval_C_mul, h2, mul_eq_zero, or_iff_right (inv_ne_zero h7)]
  · obtain ⟨q, w747348, -, w583709⟩ := Polynomial.lifts_and_natDegree_eq_and_monic a2 a1
    obtain ⟨x, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1
      (show IsIntegral O δ from ⟨q, w583709, by rwa [← Polynomial.eval_map, w747348]⟩)
    exact x.2

theorem v662648 [IsAlgClosed Ω] (O : ValuationSubring Ω) (hO : Over k O) {β P : MvPolynomial σ k} {m : ℕ}
    (hβ : β.IsHomogeneous m) {c : σ → k} (hc : eval c β ≠ 0) {s : σ → Ω} (hs : ∀ i, s i ∈ O)
    (hsep : ∀ δ, aeval (v532100 s c δ) β = 0 → aeval (v532100 s c δ) (w396367 c β) ≠ 0)
    (hP : ∀ s' : σ → Ω, (∀ i, s' i ∈ O) → aeval s' β = 0 → O.valuation (aeval s' P) ≤ O.valuation (aeval s' (w396367 c β)))
    {δ : Ω} (hδ : δ ∈ O) (w159613 : ∀ δ', aeval (v532100 s c δ') β = 0 → O.valuation δ ≤ O.valuation δ') :
    O.valuation (aeval s P) * O.valuation δ ≤ O.valuation (aeval s β) := by
  classical
  obtain ⟨h, a1, -, a3, w560602, w531508, w142267, a7⟩ := w169853 O hO hβ hc hs
  obtain ⟨f, w747348, w583709, -⟩ := v074849 O hO P c hs
  have w702372 : v532100 s c 0 = s := funext fun i => by simp [v532100]
  rw [← w702372, ← w560602, ← w583709]
  by_cases h0 : h.eval 0 = 0
  · have := w159613 0 ((w142267 0).1 h0)
    rw [map_zero, le_zero_iff] at this
    simp [this]
  have hr : ∀ b, b ∈ h.roots.toFinset ↔ h.eval b = 0 := fun b => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots a1.ne_zero]; rfl
  have hd : ∀ b, h.eval b = 0 → O.valuation (h.derivative.eval b) ≠ 0 := fun b hb =>
    w531508 b ▸ (Valuation.ne_zero_iff _).2 (hsep b ((w142267 b).1 hb))
  have hn : h.roots.Nodup := Multiset.nodup_iff_count_le_one.2 fun b => by
    rw [Polynomial.count_roots]
    by_contra h1
    obtain ⟨h2, h3⟩ := (Polynomial.one_lt_rootMultiplicity_iff_isRoot a1.ne_zero).1 (not_le.1 h1)
    exact hd b h2 ((Valuation.zero_iff _).2 h3)
  have e1 : Lagrange.nodal h.roots.toFinset id = h := by
    rw [Lagrange.nodal_eq, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hn.dedup]
    exact ((IsAlgClosed.splits h).eq_prod_roots_of_monic a1).symm
  have e2 : (f /ₘ h).eval 0 ∈ O := by
    obtain ⟨q, rfl, -, c2⟩ := Polynomial.lifts_and_natDegree_eq_and_monic a3 a1
    obtain ⟨f, rfl⟩ := (Polynomial.mem_lifts f).1 (w263279 w747348)
    rw [← Polynomial.map_divByMonic _ c2, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
    exact Subtype.property _
  have w694113 : ∀ x, f.eval x = (f %ₘ h).eval x + h.eval x * (f /ₘ h).eval x := fun x => by
    rw [← Polynomial.eval_mul, ← Polynomial.eval_add, Polynomial.modByMonic_add_div]
  have w033666 := Lagrange.eq_interpolate (s := h.roots.toFinset) (v := id) (f := f %ₘ h) (Set.injOn_id _) (by
    rw [← Lagrange.degree_nodal (v := id), e1]; exact Polynomial.degree_modByMonic_lt f a1)
  rw [w694113, w033666, Lagrange.eval_interpolate_not_at_node (v := id) _ fun b hb (h1 : 0 = b) => h0 (h1.symm ▸ (hr b).1 hb),
    e1, ← mul_add, map_mul,
    mul_assoc, ← map_mul, add_mul, Finset.sum_mul]
  refine mul_le_of_le_one_right' (O.valuation.map_add_le (O.valuation.map_sum_le fun b hb => ?_)
    ((O.valuation_le_one_iff _).2 (mul_mem e2 hδ)))
  have c1 := (hr b).1 hb
  have c2 : (f %ₘ h).eval b = f.eval b := by rw [w694113, c1, zero_mul, add_zero]
  have w915672 : b ≠ 0 := fun h1 => h0 (h1 ▸ c1)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hb, e1, id, c2, mul_assoc, mul_mul_mul_comm, map_mul O.valuation,
    zero_sub]
  refine mul_le_one' ?_ ?_ <;> rw [map_mul, map_inv₀]
  · rw [inv_mul_le_one₀ (zero_lt_iff.2 (hd b c1)), w531508, w583709]
    exact hP _ (fun i => sub_mem (hs i) (mul_mem (a7 b c1) (hO _))) ((w142267 b).1 c1)
  · rw [Valuation.map_neg, inv_mul_le_one₀ ((Valuation.pos_iff _).2 w915672)]
    exact w159613 b ((w142267 b).1 c1)


theorem w409602 [IsAlgClosed Ω] [Nonempty σ] (O : ValuationSubring Ω) (hO : Over k O) {β : MvPolynomial σ k} {m : ℕ}
    (hβ : β.IsHomogeneous m) (hm : 0 < m) {c : σ → σ → k} (hc : ∀ i, eval (c i) β ≠ 0) {s : σ → Ω} (hs : ∀ i, s i ∈ O) :
    ∃ i δ, δ ∈ O ∧ aeval (v532100 s (c i) δ) β = 0 ∧
      ∀ i' δ', aeval (v532100 s (c i') δ') β = 0 → O.valuation δ ≤ O.valuation δ' := by
  classical
  choose h a1 a2 _ _ _ w142267 a7 using fun i => w169853 O hO hβ (hc i) hs
  have hr : ∀ i b, (⟨i, b⟩ : Σ _ : σ, Ω) ∈ Finset.univ.sigma (fun i => (h i).roots.toFinset) ↔ (h i).eval b = 0 :=
    fun i b => by simp [(a1 i).ne_zero]
  obtain ⟨i⟩ := ‹Nonempty σ›
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_root (h i) (Polynomial.natDegree_pos_iff_degree_pos.1 (a2 i ▸ hm)).ne'
  obtain ⟨⟨j, δ⟩, h1, h2⟩ := Finset.exists_min_image _ (fun p : Σ _ : σ, Ω => O.valuation p.2) ⟨_, (hr i b).2 hb⟩
  exact ⟨j, δ, a7 j δ ((hr j δ).1 h1), (w142267 j δ).1 ((hr j δ).1 h1), fun i' δ' h3 => h2 _ ((hr i' δ').2 ((w142267 i' δ').2 h3))⟩


theorem w164239 {D : Ideal (MvPolynomial σ k)} (hD : Hom D) : ∃ (L N : ℕ) (h : Fin N → MvPolynomial σ k),
    (∀ a, h a ∈ D ∧ (h a).IsHomogeneous L) ∧ ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (O : ValuationSubring Ω) (z : σ → Ω),
      Over k O → w874281 O z = 1 → (∀ a, O.valuation (aeval z (h a)) < 1) → ∀ P ∈ D, O.valuation (aeval z P) < 1 := by
  classical
  obtain ⟨G, hG⟩ := IsNoetherian.noetherian D
  let ε := (Fintype.equivFin (G × Fin (G.sup totalDegree + 1) × σ)).symm
  refine ⟨G.sup totalDegree, _, fun a => X (ε a).2.2 ^ (G.sup totalDegree - (ε a).2.1) *
    homogeneousComponent (ε a).2.1 (ε a).1.1, fun a => ⟨D.mul_mem_left _ (hD _ (hG ▸ Submodule.subset_span (ε a).1.2) _), ?_⟩,
    fun Ω _ _ O z hO hz h P hP => ?_⟩
  · convert (isHomogeneous_X_pow (ε a).2.2 _).mul (homogeneousComponent_isHomogeneous (ε a).2.1 (ε a).1.1) using 1
    have := (ε a).2.1.2
    omega
  have h1 : ∀ i, O.valuation (z i) ≤ 1 := fun i => hz ▸ Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
  obtain ⟨i, hi⟩ : ∃ i, O.valuation (z i) = 1 := by
    by_contra hc
    exact ((Finset.sup_lt_iff (bot_le.trans_lt zero_lt_one)).2 fun i _ => (h1 i).lt_of_ne fun h => hc ⟨i, h⟩).ne hz
  have h2 : ∀ Q : MvPolynomial σ k, O.valuation (aeval z Q) ≤ 1 := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C c => rw [aeval_C]; exact (O.valuation_le_one_iff _).2 (hO c)
    | add P Q hP hQ => rw [map_add]; exact O.valuation.map_add_le hP hQ
    | mul_X P j hP => rw [map_mul, map_mul, aeval_X]; exact mul_le_one' hP (h1 j)
  rw [← hG] at hP
  induction hP using Submodule.span_induction with
  | mem x hx =>
    rw [← sum_homogeneousComponent x, map_sum]
    refine O.valuation.map_sum_lt one_ne_zero fun j hj => ?_
    simpa [hi] using h (ε.symm (⟨x, hx⟩, ⟨j, (Finset.mem_range.1 hj).trans_le
      (Nat.succ_le_succ (Finset.le_sup (f := totalDegree) hx))⟩, i))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact O.valuation.map_add_lt hx hy
  | smul a x _ hx => rw [smul_eq_mul, map_mul, map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (h2 a)) hx


theorem v479796 {r : ℕ} {ω : Fin r → σ → Ω} (h : LinearIndependent Ω ω) : ∃ ρ : Fin r → σ,
    (Matrix.of fun j l => ω j (ρ l)).det ≠ 0 ∧ ∀ (c : Fin r → Ω) (j : Fin r),
      ((Matrix.of fun j l => ω j (ρ l)).updateRow j fun l => (∑ j', c j' • ω j') (ρ l)).det =
        c j * (Matrix.of fun j l => ω j (ρ l)).det := by
  classical
  obtain ⟨κ, a, ha, h1, h2⟩ := exists_linearIndependent' Ω (Matrix.of ω).col
  haveI := Fintype.ofInjective a ha
  have h3 : Fintype.card κ = r := by
    rw [linearIndependent_iff_card_eq_finrank_span.1 h2, Set.finrank, h1, ← Matrix.rank_eq_finrank_span_cols,
      LinearIndependent.rank_matrix (M := Matrix.of ω) h, Fintype.card_fin]
  refine ⟨a ∘ (Fintype.equivFinOfCardEq h3).symm, ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_cols_iff_isUnit.1 (h2.comp _ (Fintype.equivFinOfCardEq h3).symm.injective))).ne_zero,
    fun c j => ?_⟩
  convert Matrix.det_updateRow_sum _ j c using 3
  ext l
  simp


theorem v034202 [IsAlgClosed k] (hf : Algebra.trdeg k Ω < Cardinal.aleph0) (φ : Ω →ₐ[k] Ω) (T : (σ → Ω) → σ → Ω)
    (hT : ∀ (r : ℕ) (c : Fin r → Ω) (ω : Fin r → σ → Ω), T (∑ j, c j • ω j) = ∑ j, φ (c j) • T (ω j))
    (hI : ∀ (r : ℕ) (ω : Fin r → σ → Ω), LinearIndependent Ω ω → LinearIndependent Ω fun j => T (ω j))
    (V : Set (σ → Ω)) (hV : ∀ ω ∈ V, T ω ∈ V) (η : Fin (Fintype.card σ + 1) → σ → Ω) (hη : ∀ j, η j ∈ V)
    (hi : LinearIndependent k η) : ∃ (r q : ℕ) (ω : Fin r → σ → Ω) (c : Fin q × Fin r → Ω), (∀ j, ω j ∈ V) ∧
      LinearIndependent Ω ω ∧ (∀ l, ∑ j, c (l, j) • ω j ∈ V) ∧ (∀ a, IsAlgebraic (adjoin k (Set.range c)) (φ (c a))) ∧
      ∃ a, Transcendental k (c a) := by
  classical
  obtain ⟨r, ω, a1, a2, a3⟩ : ∃ (r : ℕ) (ω : Fin r → σ → Ω), (∀ j, ω j ∈ V) ∧ LinearIndependent Ω ω ∧
      ∀ x : V, x.1 ∈ Submodule.span Ω (Set.range ω) := by
    obtain ⟨κ, s, -, h1, h2⟩ := exists_linearIndependent' Ω fun x : V => x.1
    haveI := h2.finite
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    rw [← e.symm.surjective.range_comp] at h1
    exact ⟨r, fun j => s (e.symm j), fun j => (s _).2, h2.comp e.symm e.symm.injective,
      fun x => h1.ge (Submodule.subset_span ⟨x, rfl⟩)⟩
  choose co w734129 using fun x => (Submodule.mem_span_range_iff_exists_fun Ω).1 (a3 x)
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid k Ω).exists_isBasis (Set.range fun p : V × Fin r => co p.1 p.2)
    (Set.subset_univ _)
  have w747348 : AlgebraicIndependent k fun b : B => (b : Ω) := hB.indep
  haveI : Finite B := Cardinal.lt_aleph0_iff_finite.1 (w747348.cardinalMk_le_trdeg.trans_lt hf)
  obtain ⟨q, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  choose g hg using fun b : B => hB.subset b.2
  let c : Fin q × Fin r → Ω := fun a => co (g (e.symm a.1)).1 a.2
  have w583709 : ∀ x j, IsAlgebraic (adjoin k (Set.range c)) (co x j) := fun x j => by
    have := (AlgebraicIndependent.matroid k Ω).closure_subset_closure (X := B) (Y := Set.range c)
      (fun b hb => ⟨(e ⟨b, hb⟩, (g ⟨b, hb⟩).2), by simpa [c] using hg ⟨b, hb⟩⟩) (hB.subset_closure ⟨(x, j), rfl⟩)
    rw [AlgebraicIndependent.matroid_closure_eq] at this
    exact isAlgebraic_adjoin_iff.2 this
  refine ⟨r, q, ω, c, a1, a2, fun l => (w734129 (g (e.symm l)).1).symm ▸ (g (e.symm l)).1.2, fun a => ?_, ?_⟩
  · let F := algebraicClosure (adjoin k (Set.range c)) Ω
    let w803227 : V → Fin r → F := fun x j => ⟨co x j, mem_algebraicClosure_iff.2 (w583709 x j)⟩
    let G := Fintype.linearCombination F fun j => w803227 ⟨_, hV _ (a1 j)⟩
    have c1 : ∀ x : Fin r → F, ∑ j, (x j : Ω) • T (ω j) = ∑ l, (G x l : Ω) • ω l := fun x => by
      have : ∀ l, (G x l : Ω) = ∑ j, (x j : Ω) * co ⟨_, hV _ (a1 j)⟩ l := fun l => by
        simp [G, w803227, Fintype.linearCombination_apply]
      simp only [this, Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.smul_sum, w734129]
    have c2 := Fintype.linearIndependent_iff.1 (hI r ω a2)
    have w915672 : Function.Injective G := (injective_iff_map_eq_zero G).2 fun x hx =>
      funext fun j => Subtype.ext (c2 (fun j => x j) (by rw [c1, hx]; simp) j)
    obtain ⟨x, hx⟩ := LinearMap.injective_iff_surjective.1 w915672 (w803227 ⟨_, hV _ (g (e.symm a.1)).1.2⟩)
    have w905775 := c2 (fun j => φ (co (g (e.symm a.1)).1 j) - x j) (by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [← hT, w734129, c1, hx]
      exact sub_eq_zero.2 (w734129 ⟨_, hV _ (g (e.symm a.1)).1.2⟩).symm) a.2
    rw [show φ (c a) = x a.2 from sub_eq_zero.1 w905775]
    exact mem_algebraicClosure_iff.1 (x a.2).2
  · by_contra h
    push Not at h
    haveI : Algebra.IsAlgebraic k (adjoin k (Set.range c)) := isAlgebraic_adjoin (by
      rintro _ ⟨a, rfl⟩; exact (not_not.1 (h a)).isIntegral)
    choose d hd using fun x j => minpoly.mem_range_of_degree_eq_one k (co x j)
      (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible ((w583709 x j).restrictScalars k).isIntegral))
    haveI := FiniteDimensional.span_of_finite k (Set.finite_range ω)
    have c1 : Submodule.span k (Set.range η) ≤ Submodule.span k (Set.range ω) := Submodule.span_le.2 (by
      rintro _ ⟨j, rfl⟩
      refine (Submodule.mem_span_range_iff_exists_fun k).2 ⟨d ⟨_, hη j⟩, Eq.trans ?_ (w734129 ⟨_, hη j⟩)⟩
      exact Finset.sum_congr rfl fun l _ => by rw [← hd, algebraMap_smul])
    have c2 := (Submodule.finrank_mono c1).trans (finrank_range_le_card ω)
    have w915672 := a2.fintype_card_le_finrank
    rw [finrank_span_eq_card hi, Fintype.card_fin] at c2
    rw [Module.finrank_fintype_fun_eq_card] at w915672
    omega


end
end w955610.v855993
