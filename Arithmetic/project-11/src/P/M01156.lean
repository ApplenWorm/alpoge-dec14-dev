module
public import P.M84431

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace w563048.V

variable {k F : Type} [Field k] [Field F] [Algebra k F] {t : F}
open Polynomial

theorem w425345 (P : v921748 k F) (a : k) : P.1 (algebraMap k F a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | h
  · simp
  · exact (P.2.2 a h).le

theorem w820652 (P : v921748 k F) {f : F} {a b : k} (ha : P.1 (f - algebraMap k F a) < 1)
    (hb : P.1 (f - algebraMap k F b) < 1) : a = b := by
  by_contra c
  have := P.1.map_sub_lt hb ha
  rw [sub_sub_sub_cancel_left, ← map_sub, P.2.2 _ (sub_ne_zero.2 c)] at this
  exact this.false

theorem w308372 (P : v921748 k F) {f : F} {a : k} (ha : P.1 (f - algebraMap k F a) < 1) :
    P.1 f ≤ 1 := by
  simpa using P.1.map_add_le ha.le (w425345 P a)

theorem w044177 [IsAlgClosed k] {u : F} (h : ∀ a, algebraMap k F a ≠ u) : Transcendental k u := fun c =>
  (minpoly.mem_range_of_degree_eq_one k u (IsAlgClosed.degree_eq_one_of_irreducible k
    (minpoly.irreducible c.isIntegral))).elim h

theorem w814209 (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) (q : k[X]) : P.1 (aeval f q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w425345 P _) (pow_le_one' hf _)

theorem w827145 (h : Transcendental k t) : ∃ (_ : Algebra k[X] k⟮t⟯) (_ : Algebra k[X] F)
    (_ : IsScalarTower k[X] k⟮t⟯ F) (_ : IsFractionRing k[X] k⟮t⟯),
    ∀ q, algebraMap k[X] F q = aeval t q := by
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom.toAlgebra
  let _ : Algebra k[X] F := (aeval t).toRingHom.toAlgebra
  have e : ∀ q, algebraMap k⟮t⟯ F (algebraMap k[X] k⟮t⟯ q) = aeval t q := fun q =>
    (aeval_algebraMap_apply F (AdjoinSimple.gen k t) q).symm
  have : FaithfulSMul k[X] k⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b w219224 =>
    transcendental_iff_injective.1 h (by rw [← e, ← e, w219224])
  refine ⟨_, _, IsScalarTower.of_algebraMap_eq fun q => (e q).symm,
    IsFractionRing.of_field _ _ fun z => ?_, fun _ => rfl⟩
  obtain ⟨a, b, w219224⟩ := (mem_adjoin_simple_iff k z.1).1 z.2
  exact ⟨a, b, (algebraMap k⟮t⟯ F).injective (by rw [map_div₀, e, e]; exact w219224)⟩

theorem w068196 (h : Transcendental k t) [FiniteDimensional k⟮t⟯ F] [Algebra.IsSeparable k⟮t⟯ F]
    (O : ValuationSubring F) (top : O ≠ ⊤) (hk : ∀ a : k, algebraMap k F a ∈ O) (ht : t ∈ O) :
    ∃ P : v921748 k F, P.1.valuationSubring = O := by
  obtain ⟨_, _, _, _, e⟩ := w827145 h
  let A := integralClosure k[X] F
  have : IsDedekindDomain A := integralClosure.isDedekindDomain k[X] k⟮t⟯ F
  have : IsFractionRing A F := integralClosure.isFractionRing_of_finite_extension k⟮t⟯ F
  have m : ∀ q, algebraMap k[X] F q ∈ O := fun q => by
    rw [e, aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact mul_mem (hk _) (pow_mem ht _)
  let _ : Algebra k[X] O := ((algebraMap k[X] F).codRestrict O m).toAlgebra
  have : IsScalarTower k[X] O F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have m' : ∀ x : A, x.1 ∈ O := fun x => by
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (x.2.tower_top (A := O))
    exact hy ▸ y.2
  let I := (IsLocalRing.maximalIdeal O).comap ((algebraMap A F).codRestrict O m')
  have inv : ∀ s ∉ I, (algebraMap A F s)⁻¹ ∈ O := fun s hs => by
    rw [← O.valuation_le_one_iff, map_inv₀,
      show O.valuation (algebraMap A F s) = 1 from (O.valuation_eq_one_iff ⟨_, m' s⟩).1
        (IsLocalRing.notMem_maximalIdeal.1 hs), inv_one]
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨I, Ideal.comap_isPrime _ _, fun c => top
    (eq_top_iff.2 fun x _ => by
      obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := A) x
      rw [div_eq_mul_inv]
      exact mul_mem (m' a) (inv s (by rw [c]; exact nonZeroDivisors.ne_zero hs)))⟩
  refine ⟨⟨v.valuation F, v.valuation_surjective F, fun a ha => ?_⟩,
    v.valuationSubringAtPrime_eq_valuationSubring.symm.trans
      (ValuationSubring.eq_of_le_of_ne_top _ ?_ top)⟩
  · have w219224 : ∀ a : k, v.valuation F (algebraMap k F a) ≤ 1 := fun a => by
      rw [← aeval_C t, ← e]
      exact v.valuation_le_one (algebraMap k[X] A _)
    refine (w219224 a).antisymm ?_
    have := w219224 a⁻¹
    rwa [map_inv₀, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
      ((_root_.map_ne_zero _).2 ha)))] at this
  · rintro x ⟨a, s, hs, rfl⟩
    exact mul_mem (m' a) (by simpa using inv s hs)

theorem w579374 (P : v921748 k F) : P.1 P.u = WithZero.exp (-1) := (P.2.1 _).choose_spec

theorem w499653 (P : v921748 k F) : P.u ≠ 0 := fun e => by simpa [e] using (w579374 P).symm

theorem w380809 [IsAlgClosed k] (P : v921748 k F) (h₀ : t ≠ 0) (h₁ : P.1 t ≠ 1) : Transcendental k t :=
  w044177 fun a e => h₁ (e ▸ P.2.2 a fun c => h₀ (by rw [← e, c, map_zero]))

theorem w412397 [IsAlgClosed k] (P : v921748 k F) : Transcendental k P.u := w380809 P (w499653 P) (by
  rw [w579374, ← WithZero.exp_zero, Ne, WithZero.exp_inj]
  omega)

theorem w570216 {P Q : v921748 k F} (h : ∀ f, P.1 f ≤ 1 → Q.1 f ≤ 1) : P = Q := by
  have u0 : P.u ≠ 0 := w499653 P
  have w219224 : ∀ f ≠ 0, Q.1 f = WithZero.exp (-WithZero.log (P.1 f) * WithZero.log (Q.1 P.u)) :=
    fun f hf => by
      have h1 : P.1 (f * P.u ^ WithZero.log (P.1 f)) = 1 := by
        rw [map_mul, map_zpow₀, w579374 P, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
          WithZero.exp_neg, WithZero.exp_log ((_root_.map_ne_zero _).2 hf),
          mul_inv_cancel₀ ((_root_.map_ne_zero _).2 hf)]
      have h2 := h _ (by rw [map_inv₀, h1, inv_one])
      rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2
        (mul_ne_zero hf (zpow_ne_zero _ u0))))] at h2
      have h3 := (h _ h1.le).antisymm h2
      rw [map_mul, map_zpow₀] at h3
      rw [← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_log ((_root_.map_ne_zero _).2 u0), zpow_neg]
      exact eq_inv_of_mul_eq_one_left h3
  have h1 := w219224 Q.u (w499653 Q)
  rw [w579374 Q, WithZero.exp_inj] at h1
  have h2 : WithZero.log (Q.1 P.u) ≤ 0 := by
    rw [WithZero.log_le_iff_le_exp ((_root_.map_ne_zero _).2 u0)]
    exact h _ (by rw [w579374 P, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
  have h3 : WithZero.log (Q.1 P.u) = -1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_neg_one' h1.symm with e | e <;> omega
  refine Subtype.ext (Valuation.ext fun f => ?_)
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [w219224 f hf, h3, neg_mul_neg, mul_one, WithZero.exp_log ((_root_.map_ne_zero _).2 hf)]

theorem w501350 [h : w523590 k F] {u : F} (hu : Transcendental k u) : FiniteDimensional k⟮u⟯ F := by
  obtain ⟨t, ht, _⟩ := h.ex
  let e := RatFunc.algEquivOfTranscendental t ht
  let _ : Algebra (RatFunc k) F := ((algebraMap k⟮t⟯ F).comp e.toRingHom).toAlgebra
  have : FunctionField k F := Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F)
    (RingHom.ext fun x => congrArg (algebraMap k⟮t⟯ F) (e.apply_symm_apply x))
  have : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun a =>
    (congrArg (algebraMap k⟮t⟯ F) (e.commutes a)).symm
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hu

theorem w143300 [IsAlgClosed k] [w523590 k F] (P : v921748 k F) {f : F} (hf : P.1 f ≤ 1) :
    ∃ a : k, P.1 (f - algebraMap k F a) < 1 := by
  obtain ⟨_, _, _, _, e⟩ := w827145 (w412397 P)
  have := w501350 (w412397 P)
  obtain ⟨Q, w828684, hQ⟩ := (IsFractionRing.isAlgebraic_iff k[X] k⟮P.u⟯ F).2
    (Algebra.IsAlgebraic.isAlgebraic f)
  have u1 : P.1 P.u < 1 := by rw [w579374 P, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  obtain ⟨n, Q, h1, rfl⟩ := WfDvdMonoid.max_power_factor' w828684 (x := C X)
    fun c => not_isUnit_X (isUnit_C.1 c)
  rw [map_mul, map_pow, aeval_C, e, aeval_X, mul_eq_zero, or_iff_right
    (pow_ne_zero _ (w499653 P))] at hQ
  let g := Q.map (evalRingHom 0)
  have w586492 : g ≠ 0 := fun c => h1 ((C_dvd_iff_dvd_coeff _ _).2 fun i => X_dvd_iff.2 (by
    simpa [g, coeff_zero_eq_eval_zero] using congrArg (coeff · i) c))
  have h2 : P.1 (aeval f g) < 1 := by
    rw [← P.1.map_neg, ← zero_sub, ← hQ, aeval_eq_sum_range,
      aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le), ← Finset.sum_sub_distrib]
    refine P.1.map_sum_lt one_ne_zero fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, ← sub_mul, e, coeff_map, coe_evalRingHom,
      ← coeff_zero_eq_eval_zero, ← aeval_C P.u, ← map_sub,
      ← eq_sub_of_add_eq (X_mul_divX_add _), map_mul, map_mul, map_mul, aeval_X, map_pow, mul_assoc]
    exact (mul_le_of_le_one_right' (mul_le_one' (w814209 P u1.le _) (pow_le_one' hf _))).trans_lt u1
  by_contra! c
  rw [(IsAlgClosed.splits g).eq_prod_roots, map_mul, map_mul, aeval_C,
    P.2.2 _ (leadingCoeff_ne_zero.2 w586492), one_mul, map_multiset_prod, map_multiset_prod] at h2
  refine h2.not_ge (Multiset.one_le_prod_of_one_le fun x hx => ?_)
  simp only [Multiset.map_map, Multiset.mem_map] at hx
  obtain ⟨a, -, rfl⟩ := hx
  simpa using c a

theorem w054238 [IsAlgClosed k] [h : w523590 k F] :
    ∃ t : F, Transcendental k t ∧ Algebra.IsSeparable k⟮t⟯ F := by
  obtain ⟨t, ht, _⟩ := h.ex
  have : Algebra.EssFiniteType k k⟮t⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (Set.finite_singleton t))
  have : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k k⟮t⟯ F
  obtain ⟨s, h1, h2⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have h3 : IsTranscendenceBasis k fun _ : Unit => t :=
    (algebraicIndependent_unique_type_iff.2 ht).isTranscendenceBasis_iff_isAlgebraic.2 (by
      rw [← isAlgebraic_adjoin_iff_top, Set.range_const]
      infer_instance)
  have h4 := h1.cardinalMk_eq h3
  rw [Cardinal.mk_coe_finset, Cardinal.mk_punit, Nat.cast_eq_one, Finset.card_eq_one] at h4
  obtain ⟨u, rfl⟩ := h4
  exact ⟨u, h1.1.transcendental ⟨u, by simp⟩, by rwa [Finset.coe_singleton] at h2⟩

theorem w937289 [IsAlgClosed k] [w523590 k F] (ht : Transcendental k t)
    (h : ∀ p : ℕ, p ≠ 1 → ∀ x, x ^ p ≠ t) : Algebra.IsSeparable k⟮t⟯ F := by
  have := w501350 ht
  obtain _ | ⟨p, hp, _⟩ := CharP.exists' k
  · infer_instance
  have : ExpChar k p := .prime hp.out
  have : CharP F p := .of_ringHom_of_ne_zero (algebraMap k F) p hp.out.ne_zero
  have : ExpChar F p := .prime hp.out
  obtain ⟨s, hs, _⟩ := w054238 (k := k) (F := F)
  let E : Subfield F := (frobenius F p).fieldRange
  have mem : ∀ x, x ^ p ∈ E := fun x => ⟨x, rfl⟩
  have root : ∀ x : F, aeval x (X ^ p - C (⟨_, mem x⟩ : E)) = 0 := fun x => by
    rw [map_sub, map_pow, aeval_X, aeval_C]
    exact sub_self _
  have int : ∀ x : F, IsIntegral E x := fun x => ⟨_, monic_X_pow_sub_C _ hp.out.ne_zero, root x⟩
  have h1 : E⟮s⟯ = ⊤ := eq_top_iff.2 fun x _ => by
    have a : ∀ z : k⟮s⟯, (z : F) ∈ E⟮s⟯ := fun z =>
      (adjoin_simple_le_iff (K := E⟮s⟯.toSubfield.toIntermediateField (K := k) fun a => by
        obtain ⟨b, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.out.pos
        rw [map_pow]
        exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩)).2 (mem_adjoin_simple_self E s) z.2
    have b : x ∈ adjoin k⟮s⟯ Set.univ := subset_adjoin _ _ trivial
    rw [adjoin_eq_adjoin_pow_expChar_of_isSeparable' k⟮s⟯ F Set.univ p] at b
    refine (adjoin_le_iff (T := E⟮s⟯.toSubfield.toIntermediateField a)).2 ?_ b
    rintro _ ⟨y, -, rfl⟩
    exact E⟮s⟯.algebraMap_mem ⟨_, mem _⟩
  have : FiniteDimensional E (⊤ : IntermediateField E F) := h1 ▸ adjoin.finiteDimensional (int s)
  have w403806 : Irreducible (X ^ p - C (⟨_, mem t⟩ : E)) :=
    X_pow_sub_C_irreducible_of_prime hp.out fun b e => by
      obtain ⟨y, hy⟩ := b.2
      refine h p hp.out.ne_one y ((frobenius F p).injective ?_)
      rw [← frobenius_def, hy]
      exact congrArg Subtype.val e
  have d1 : (minpoly E t).natDegree = p := by
    rw [← minpoly.eq_of_irreducible_of_monic w403806 (root t) (monic_X_pow_sub_C _ hp.out.ne_zero),
      natDegree_X_pow_sub_C]
  have d2 : (minpoly E s).natDegree ≤ p := (natDegree_le_natDegree (minpoly.min E s
    (monic_X_pow_sub_C _ hp.out.ne_zero) (root s))).trans natDegree_X_pow_sub_C.le
  have h2 : E⟮t⟯ = ⊤ := eq_of_le_of_finrank_le le_top (by
    rwa [← h1, adjoin.finrank (int s), adjoin.finrank (int t), d1])
  have h3 : ∀ M : Subfield F, (∀ x, x ^ p ∈ M) → t ∈ M → ∀ x, x ∈ M := fun M a b x =>
    (adjoin_simple_le_iff (K := M.toIntermediateField (K := E) fun ⟨_, y, e⟩ => e ▸ a y)).2 b
      (h2.ge trivial)
  let K := separableClosure k⟮t⟯ F
  have h4 : ∀ n, (∀ x : F, x ^ p ^ n ∈ K) → ∀ x, x ∈ K := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      refine fun a => ih (h3 (K.toSubfield.comap (iterateFrobenius F p n)) (fun x => ?_) ?_)
      · change (x ^ p) ^ p ^ n ∈ K
        rw [← pow_mul, ← pow_succ']
        exact a x
      · exact pow_mem (K.algebraMap_mem (AdjoinSimple.gen k t)) _
  have : ExpChar K p := expChar_of_injective_ringHom ((algebraMap k⟮t⟯ K).comp
    (algebraMap k k⟮t⟯)).injective p
  refine (separableClosure.eq_top_iff _ _).1 (eq_top_iff.2 fun x _ =>
    h4 (IsPurelyInseparable.exponent K F) (fun y => ?_) x)
  obtain ⟨z, hz⟩ := IsPurelyInseparable.exponent_def' K p y
  exact hz ▸ z.2

theorem w708705 (Q : v921748 k F) {y : F} (h : Q.1 y < 1) (z : F) (m : ℤ) :
    ∀ᶠ N : ℕ in Filter.atTop, Q.1 (z * y ^ N) < WithZero.exp m := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have h1 : Q.1 y ≤ WithZero.exp (-1) := by
    rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
    simpa using h
  filter_upwards [Filter.eventually_gt_atTop (WithZero.log (Q.1 z) - m).toNat] with N hN
  rw [map_mul, map_pow, ← WithZero.exp_log ((_root_.map_ne_zero Q.1).2 hz)]
  refine (mul_le_mul_right (pow_le_pow_left' h1 _) _).trans_lt ?_
  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_lt_exp]
  simp only [smul_neg, nsmul_eq_mul, mul_one]
  omega

theorem w939929 (Q : v921748 k F) {y : F} (h : 1 < Q.1 y) : Q.1 (y / (1 + y)) = 1 := by
  rw [map_div₀, Q.1.map_add_eq_of_lt_right (by rwa [map_one]), div_self (zero_lt_one.trans h).ne']

theorem w018880 (Q : v921748 k F) {y : F} (h : Q.1 y < 1) : Q.1 (y / (1 + y)) = Q.1 y := by
  rw [map_div₀, Q.1.map_one_add_of_lt h, div_one]

theorem w821339 {P Q : v921748 k F} (h : P ≠ Q) : ∃ z, 1 < P.1 z ∧ Q.1 z < 1 := by
  have c : ∀ {P Q : v921748 k F}, P ≠ Q → ∃ a, P.1 a ≤ 1 ∧ 1 < Q.1 a := fun h => by
    by_contra! e
    exact h (w570216 e)
  obtain ⟨a, a1, a2⟩ := c h
  obtain ⟨b, w747348, w583709⟩ := c h.symm
  have a0 : a ≠ 0 := fun e => by simp [e] at a2
  refine ⟨b / a, ?_, ?_⟩ <;> rw [map_div₀]
  · exact (one_lt_div₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 a0))).2 (a1.trans_lt w583709)
  · exact (div_lt_one₀ (zero_lt_one.trans a2)).2 (w747348.trans_lt a2)

theorem w896372 (P : v921748 k F) (S : Finset (v921748 k F)) (h : P ∉ S) :
    ∃ y, 1 < P.1 y ∧ ∀ Q ∈ S, Q.1 y < 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨P.u⁻¹, ?_, by simp⟩
    rw [map_inv₀, w579374, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  | insert R S _ ih =>
    rw [Finset.mem_insert, not_or] at h
    obtain ⟨y, w223984, y2⟩ := ih h.2
    obtain ⟨z, w617143, w020316⟩ := w821339 h.1
    obtain ⟨N, h1, h2⟩ := (((Filter.eventually_all_finset S).2 fun Q hQ =>
      w708705 Q (y2 Q hQ) z 0).and (Filter.eventually_ne_atTop 0)).exists
    have p1 : 1 < P.1 (y ^ N) := by rw [map_pow]; exact one_lt_pow₀ w223984 h2
    rcases le_or_gt (R.1 y) 1 with c | c
    · refine ⟨z * y ^ N, by rw [map_mul]; exact one_lt_mul_of_lt_of_le' w617143 p1.le,
        (Finset.forall_mem_insert ..).2 ⟨?_, h1⟩⟩
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right' (pow_le_one' c _)).trans_lt w020316
    · refine ⟨z * (y ^ N / (1 + y ^ N)), by rwa [map_mul, w939929 P p1, mul_one],
        (Finset.forall_mem_insert ..).2 ⟨?_, fun Q hQ => ?_⟩⟩
      · rwa [map_mul, w939929 R (by rw [map_pow]; exact one_lt_pow₀ c h2), mul_one]
      · rw [map_mul, w018880 Q (by rw [map_pow]; exact pow_lt_one' (y2 Q hQ) h2), ← map_mul]
        exact h1 Q hQ

theorem w356062 (S : Finset (v921748 k F)) (a : v921748 k F → F) (n : v921748 k F → ℤ) :
    ∃ f : F, ∀ P ∈ S, P.1 (f - a P) = WithZero.exp (n P) := by
  classical
  have key : ∀ (P : v921748 k F) (b : F), ∃ e, P.1 (e - b) < WithZero.exp (n P) ∧
      ∀ Q ∈ S.erase P, Q.1 e < WithZero.exp (n Q) := fun P b => by
    obtain ⟨y, w223984, y2⟩ := w896372 P (S.erase P) (Finset.notMem_erase P S)
    obtain ⟨N, ⟨h1, h2⟩, h3⟩ := ((((Filter.eventually_all_finset _).2 fun Q hQ =>
      w708705 Q (y2 Q hQ) b (n Q)).and (Filter.eventually_ne_atTop 0)).and
      (w708705 P (y := y⁻¹) (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ w223984) b (n P))).exists
    have p1 : 1 < P.1 (y ^ N) := by rw [map_pow]; exact one_lt_pow₀ w223984 h2
    have p2 := P.1.map_add_eq_of_lt_right (x := 1) (y := y ^ N) (by rwa [map_one])
    have w042049 : 1 + y ^ N ≠ 0 := fun e => by
      rw [e, map_zero] at p2
      exact (zero_lt_one.trans p1).ne p2
    refine ⟨b * (y ^ N / (1 + y ^ N)), ?_, fun Q hQ => ?_⟩
    · rw [show b * (y ^ N / (1 + y ^ N)) - b = -(b * (1 + y ^ N)⁻¹) by field_simp; ring,
        Valuation.map_neg, map_mul, map_inv₀, p2, ← map_inv₀, ← map_mul, ← inv_pow]
      exact h3
    · rw [map_mul, w018880 Q (by rw [map_pow]; exact pow_lt_one' (y2 Q hQ) h2), ← map_mul]
      exact h1 Q hQ
  choose e e1 e2 using fun P => key P (a P + P.u ^ (-n P))
  refine ⟨∑ P ∈ S, e P, fun P hP => ?_⟩
  have h1 : P.1 (P.u ^ (-n P)) = WithZero.exp (n P) := by
    rw [map_zpow₀, w579374, ← WithZero.exp_zsmul]
    simp
  rw [← Finset.add_sum_erase _ _ hP, show e P + ∑ Q ∈ S.erase P, e Q - a P = P.u ^ (-n P) +
    (e P - (a P + P.u ^ (-n P)) + ∑ Q ∈ S.erase P, e Q) by ring, P.1.map_add_eq_of_lt_left, h1]
  rw [h1]
  exact P.1.map_add_lt (e1 P) (P.1.map_sum_lt WithZero.exp_ne_zero fun Q hQ =>
    e2 Q P (Finset.mem_erase.2 ⟨(Finset.ne_of_mem_erase hQ).symm, hP⟩))

end w563048.V

end
