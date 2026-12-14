import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.K.w536022
open MvPolynomial

attribute [local instance] FractionRing.liftAlgebra in
theorem w397363 {P 𝔄 κ : Type} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Algebra ℂ P] [CommRing 𝔄] [IsDomain 𝔄] [Algebra P 𝔄]
    [FaithfulSMul P 𝔄] [Module.Finite P 𝔄] [Fintype κ] (β : κ → 𝔄) (hβ : ∀ T : Subalgebra P 𝔄, (∀ i, β i ∈ T) → ∀ x, x ∈ T) :
    ∃ b : κ → ℂ, ∀ u, u = ∑ i, algebraMap ℂ P (b i) • β i → ∀ η, η = algebraMap 𝔄 (FractionRing 𝔄) u → ∀ x, IsIntegral P x →
      ∃ g : Fin (minpoly P u).natDegree → P, x = (∑ i, g i • η ^ (i : ℕ)) / (minpoly P u).derivative.aeval η := by
  classical
  have : CharZero P := charZero_of_injective_algebraMap (algebraMap ℂ P).injective
  let K := FractionRing P
  let L := FractionRing 𝔄
  let Ω := AlgebraicClosure L
  let ι := IsScalarTower.toAlgHom P 𝔄 L
  let f : (L →ₐ[K] Ω) × (L →ₐ[K] Ω) → Submodule ℂ (κ → ℂ) := fun σ => {
    carrier := {b | σ.1 (ι (∑ i, algebraMap ℂ P (b i) • β i)) = σ.2 (ι (∑ i, algebraMap ℂ P (b i) • β i))}
    add_mem' := fun a b => by
      simp only [Set.mem_setOf_eq, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib] at a b ⊢
      rw [a, b]
    zero_mem' := by simp
    smul_mem' := fun c x a => by
      simp only [Set.mem_setOf_eq, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, ← Finset.smul_sum, map_smul ι,
        AlgHom.map_smul_of_tower] at a ⊢
      rw [a] }
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).1 (Subspace.biUnion_ne_univ_of_top_notMem
    (s := (Finset.univ.filter fun σ => σ.1 ≠ σ.2).image f) fun m => by
      obtain ⟨σ, s1, s2⟩ := Finset.mem_image.1 m
      refine (Finset.mem_filter.1 s1).2 (AlgHom.coe_ringHom_injective (IsFractionRing.ringHom_ext (A := 𝔄) (hβ
        (AlgHom.equalizer ((σ.1.restrictScalars P).comp ι) ((σ.2.restrictScalars P).comp ι)) fun i => ?_)))
      have : _ = _ := s2.ge (Submodule.mem_top (x := Pi.single i 1))
      simpa [Pi.single_apply, apply_ite (algebraMap ℂ P)] using this)
  refine ⟨b, fun u hu η hη x hx => ?_⟩
  have w542239 : IsIntegral P u := Algebra.IsIntegral.isIntegral u
  have w155595 : IsIntegral P η := hη ▸ w542239.map ι
  have w748634 : Algebra.adjoin K {η} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic w155595.tower_top.isAlgebraic,
      (Field.primitive_element_iff_algHom_eq_of_eval' K Ω (fun _ => IsAlgClosed.splits _) η).2 fun σ σ' e => by_contra fun n =>
        hb (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem f (a := (σ, σ')) (by simpa using n))) (by subst hη hu; exact e))]
    rfl
  have hw : x ∈ (Algebra.traceForm K L).dualSubmodule (Algebra.adjoin P {η}).toSubmodule :=
    (LinearMap.BilinForm.mem_dualSubmodule _).2 fun y hy => Submodule.mem_one.2 (IsIntegrallyClosed.isIntegral_iff.1
      (Algebra.isIntegral_trace (hx.mul (Algebra.adjoin_le (S := integralClosure P L) (Set.singleton_subset_iff.2 w155595) hy))))
  rw [traceForm_dualSubmodule_adjoin P K w748634 w155595, hη, minpoly.isIntegrallyClosed_eq_field_fractions K L w542239, Polynomial.derivative_map,
    Polynomial.aeval_map_algebraMap, ← hη, Algebra.adjoin_singleton_eq_range_aeval] at hw
  obtain ⟨_, ⟨p, rfl⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).1 hw
  refine ⟨fun i => (p %ₘ minpoly P u).coeff i, ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun i => (p %ₘ minpoly P u).coeff i • η ^ i, ← Polynomial.aeval_eq_sum_range'
    (Polynomial.natDegree_modByMonic_lt p (minpoly.monic w542239) (minpoly.ne_one P u)), Polynomial.aeval_modByMonic_eq_self_of_root
    (by rw [hη, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]), div_eq_inv_mul]
  rfl

variable {κ τ : Type} {P Q R D : MvPolynomial κ ℂ} {i j k δ : ℕ}
def v990159 : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial (MvPolynomial κ ℂ) := aeval fun i => Polynomial.monomial 1 (X i)
theorem w944386 (P : MvPolynomial κ ℂ) (j : ℕ) : (v990159 P).coeff j = homogeneousComponent j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial μ c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl), show v990159 (monomial μ c) = Polynomial.monomial μ.degree (monomial μ c) by
      rw [monomial_eq]
      simp only [map_mul, Finsupp.prod, map_prod, map_pow, v990159, aeval_C, aeval_X, ← Polynomial.C_mul_X_pow_eq_monomial, pow_one, mul_pow,
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
      rfl, Polynomial.coeff_monomial]
    exact if_congr eq_comm rfl rfl
  | add p q hp hq => simp only [map_add, Polynomial.coeff_add, hp, hq]
theorem w483343 (h : P.IsHomogeneous j) : v990159 P = Polynomial.monomial j P := by
  refine Polynomial.ext fun n => ?_
  rw [w944386, homogeneousComponent_of_mem h, Polynomial.coeff_monomial]
  exact if_congr eq_comm rfl rfl
def v081207 (l : ℂ) : MvPolynomial κ ℂ →+* MvPolynomial κ ℂ := (Polynomial.evalRingHom (C l)).comp v990159.toRingHom
theorem w202937 (l : ℂ) (x : κ → ℂ) (P : MvPolynomial κ ℂ) : eval x (v081207 l P) = eval (l • x) P := by
  exact RingHom.congr_fun (ringHom_ext (f := (eval x).comp (v081207 l)) (g := eval (l • x)) (by simp [v081207, v990159]) (by simp [v081207, v990159, mul_comm])) P
theorem w469702 (l : ℂ) (h : P.IsHomogeneous j) : v081207 l P = P * C l ^ j := by
  exact (congrArg (Polynomial.eval (C l)) (w483343 h)).trans Polynomial.eval_monomial
theorem w429360 (V : Submodule ℂ (MvPolynomial κ ℂ)) (h : ∀ l ≠ 0, v081207 l P ∈ V) (j : ℕ) : homogeneousComponent j P ∈ V := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff V _).1 fun φ m => ?_
  have e : ∑ n ∈ (v990159 P).support, Polynomial.monomial n (φ ((v990159 P).coeff n)) = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot _ ((Set.finite_singleton 0).infinite_compl.mono fun l w702372 => by
      refine Eq.trans ?_ ((Submodule.mem_dualAnnihilator φ).1 m _ (h l w702372))
      rw [show v081207 l P = _ from Polynomial.eval_eq_sum, Polynomial.eval_finset_sum, Polynomial.sum, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.eval_monomial, ← map_pow, mul_comm _ (C _), ← smul_eq_C_mul, map_smul, mul_comm]
      rfl)
  have := congrArg (Polynomial.coeff · j) e
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.coeff_zero] at this
  rw [← w944386]
  split_ifs at this with z
  exacts [this, by rw [Polynomial.notMem_support_iff.1 z, map_zero]]
theorem w673750 {s : τ → MvPolynomial κ ℂ} (h : ∀ o, (s o).IsHomogeneous 1) (g : MvPolynomial τ ℂ) :
    (aeval s g).totalDegree ≤ g.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent g, map_sum]
  exact totalDegree_finsetSum_le fun j m => ((homogeneousComponent_isHomogeneous j g).aeval s h).totalDegree_le.trans
    ((one_mul j).le.trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 m)))
theorem v648556 {A B : Type} [CommRing A] [Field B] (φ : A →+* B) (H : Polynomial A) (p q : A) (h : φ q ≠ 0) :
    φ ((H.scaleRoots q).eval p) = 0 ↔ H.eval₂ φ (φ p / φ q) = 0 := by
  rw [← Polynomial.eval₂_at_apply, ← mul_div_cancel₀ (φ p) h, Polynomial.scaleRoots_eval₂_mul_of_commute _ _ _ (.all _ _) fun _ _ => .all _ _,
    mul_div_cancel₀ (φ p) h, mul_eq_zero, or_iff_right (pow_ne_zero _ h)]

variable {𝔄 : Type} [CommRing 𝔄] [IsDomain 𝔄] [Algebra ℂ 𝔄] (Φ : MvPolynomial κ ℂ →ₐ[ℂ] 𝔄) {Z : Set (κ → ℂ)}
def v099498 : MvPolynomial κ ℂ →+* FractionRing 𝔄 := (algebraMap 𝔄 _).comp Φ.toRingHom
def w164460 (R D : MvPolynomial κ ℂ) : Prop := (v099498 Φ).IsIntegralElem (v099498 Φ R / v099498 Φ D)
variable {Φ}
theorem w322674 : v099498 Φ P = 0 ↔ Φ P = 0 := by
  exact map_eq_zero_iff _ (IsFractionRing.injective 𝔄 _)
theorem w960392 (h : Φ D ≠ 0) : w164460 Φ R D ↔ ∃ H : Polynomial (MvPolynomial κ ℂ), H.Monic ∧ Φ ((H.scaleRoots D).eval R) = 0 := by
  exact exists_congr fun H => and_congr_right fun _ => (v648556 _ H R D (mt w322674.1 h)).symm.trans w322674
variable (hz : ∀ P, Φ P = 0 ↔ ∀ x ∈ Z, eval x P = 0) (hs : ∀ x ∈ Z, ∀ t : ℂ, t • x ∈ Z)
include hz hs
omit [IsDomain 𝔄] in
theorem w390027 (h : Φ P = 0) (l : ℂ) : Φ (v081207 l P) = 0 := by
  exact (hz _).2 fun x m => (w202937 l x P).trans ((hz _).1 h _ (hs x m l))
omit [IsDomain 𝔄] in
theorem w792773 (h : Φ P = 0) (j : ℕ) : Φ ((v990159 P).coeff j) = 0 := by
  exact w944386 P j ▸ w429360 (LinearMap.ker Φ.toLinearMap) (fun l _ => w390027 hz hs h l) j
theorem w164460.co (h : w164460 Φ R D) (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (j : ℕ) : w164460 Φ ((v990159 R).coeff j) D := by
  have mu : ∀ c R, w164460 Φ R D → w164460 Φ (c * R) D := fun c R a => by
    rw [w164460, map_mul, mul_div_assoc]; exact (v099498 Φ).isIntegralElem_map.mul _ a
  rw [w944386]
  refine w429360 ⟨⟨⟨{R | w164460 Φ R D}, fun a b => ?_⟩, by simpa using mu 0 R h⟩, fun c x a => (smul_eq_C_mul x c).symm ▸ mu _ x a⟩ (fun l w702372 => ?_) j
  · show (v099498 Φ).IsIntegralElem _
    rw [map_add, add_div]; exact RingHom.IsIntegralElem.add _ a b
  obtain ⟨H, m, e⟩ := (w960392 d0).1 h
  have c0 : Φ (C l ^ δ) ≠ 0 := by simp [w702372]
  have := (w960392 (Φ := Φ) (R := v081207 l R) (D := v081207 l D) (by rw [w469702 l d, map_mul]; exact mul_ne_zero d0 c0)).2 ⟨H.map (v081207 l), m.map _, by
    rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m]), Polynomial.eval_map, Polynomial.eval₂_at_apply]; exact w390027 hz hs e l⟩
  convert RingHom.IsIntegralElem.mul _ this ((v099498 Φ).isIntegralElem_map (x := C l ^ δ)) using 1
  rw [w469702 l d, map_mul, ← div_div, div_mul_cancel₀ _ (mt w322674.1 c0)]
  rfl
theorem low (h : R.IsHomogeneous j) (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (l : j < δ)
    (e : (v099498 Φ R / v099498 Φ D) ^ (δ + 1) = v099498 Φ P / v099498 Φ D) : Φ R = 0 := by
  have d1 := mt w322674.1 d0
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ d1) d1, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← map_sub, w322674] at e
  have := w792773 hz hs e (j * (δ + 1) + δ)
  rw [map_sub, w483343 ((h.pow _).mul d), map_mul v990159, w483343 (d.pow _), Polynomial.coeff_sub, Polynomial.coeff_monomial_same,
    ← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow', ite_eq_right (by nlinarith), sub_zero, map_mul,
    map_pow] at this
  exact pow_eq_zero_iff δ.succ_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_right d0)
theorem w053376 {N : ℕ} (d : D.IsHomogeneous δ) (d0 : Φ D ≠ 0) (h : ∀ x, (v099498 Φ).IsIntegralElem x → ∃ (m : ℕ) (c R : Fin m → _),
      (∀ a, (R a).totalDegree ≤ N ∧ w164460 Φ (R a) D) ∧ x = v099498 Φ (∑ a, R a * c a) / v099498 Φ D) (hP : P.IsHomogeneous (i + k))
    (hQ : Q.IsHomogeneous i) (q0 : Φ Q ≠ 0) (iq : w164460 Φ P Q) : ∃ (m : ℕ) (e : Fin m → ℕ) (c R : Fin m → MvPolynomial κ ℂ),
      (∀ a, e a ≤ N ∧ e a ≤ k ∧ (c a).IsHomogeneous (k - e a) ∧ (R a).IsHomogeneous (δ + e a) ∧ w164460 Φ (R a) D) ∧
        Φ (P * D - (∑ a, c a * R a) * Q) = 0 := by
  obtain ⟨m, c, R, r1, r2⟩ := h _ iq
  have ho : ∀ (P : MvPolynomial κ ℂ) j, ((v990159 P).coeff j).IsHomogeneous j := fun P j => w944386 P j ▸ homogeneousComponent_isHomogeneous j P
  rw [div_eq_div_iff (mt w322674.1 q0) (mt w322674.1 d0), ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, w322674] at r2
  have := w792773 hz hs r2 (δ + k + i)
  rw [map_sub, w483343 (hP.mul d), map_mul v990159, w483343 hQ, Polynomial.coeff_sub, Polynomial.coeff_monomial, ite_eq_left (by omega),
    Polynomial.coeff_mul_monomial] at this
  let e : Fin m × Fin (k + 1) → ℕ := fun a => if a.2 ≤ N then a.2 else 0
  refine ⟨_, e ∘ finProdFinEquiv.symm, (fun a => if a.2 ≤ N then (v990159 (c a.1)).coeff (k - e a) else 0) ∘ finProdFinEquiv.symm,
    (fun a => (v990159 (R a.1)).coeff (δ + e a)) ∘ finProdFinEquiv.symm, finProdFinEquiv.forall_congr_right.1 fun a => ?_, ?_⟩
  · simp only [Function.comp, Equiv.symm_apply_apply]
    refine ⟨?_, ?_, ?_, ho _ _, (r1 _).2.co hz hs d d0 _⟩
    · simp only [e]; split_ifs <;> omega
    · simp only [e]; split_ifs <;> omega
    · split_ifs
      exacts [ho _ _, isHomogeneous_zero _ _ _]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← this]
  simp only [Function.comp, Equiv.symm_apply_apply, map_sub, map_mul, map_sum, Polynomial.finset_sum_coeff]
  refine congrArg (_ - · * _) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, add_assoc, map_sum,
    Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range δ) fun j m => ?_, zero_add, Finset.sum_range]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [e, map_mul, Nat.add_sub_add_left]
    split_ifs with l
    · exact mul_comm _ _
    · rw [w944386 (R a) (δ + j), homogeneousComponent_eq_zero _ _ (by have := (r1 a).1; omega), map_zero, zero_mul, zero_mul]
  · have w674330 := (r1 a).2.co hz hs d d0 j
    let _ := (v099498 Φ).toAlgebra
    obtain ⟨_, _, _, -, e⟩ := h _ (IsIntegral.pow w674330 (δ + 1))
    rw [map_mul, low hz hs (ho _ j) d d0 (Finset.mem_range.1 m) e, zero_mul]

end w399838.K.w536022
