import P.M56212

namespace E291425
open IntermediateField WithZero
noncomputable section
variable {k Φ E L M : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [w030724 k Φ]
  [Field E] [Algebra k E] [w030724 k E] [Field L] [Algebra k L] [w030724 k L] [Field M] [Algebra k M] [w030724 k M]

theorem v328050 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := by
  obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := E)
  have := w084198 (k := k) (t := φ t) fun h =>
    ht ((isAlgebraic_algHom_iff φ φ.injective).1 h)
  let _ := (inclusion (adjoin_simple_le_iff.2 ⟨t, rfl⟩ : k⟮φ t⟯ ≤ φ.fieldRange)).toAlgebra
  have : IsScalarTower k⟮φ t⟯ φ.fieldRange L := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite k⟮φ t⟯ _ _

theorem w242266 (φ : E →ₐ[k] L) (w : w877358 k L) :
    ∃ p : w877358 k E × ℕ, 0 < p.2 ∧ ∀ u, w.v121985 (φ u) = p.2 * p.1.v121985 u := by
  obtain ⟨v, w573381⟩ := w718779 (k := k) (w.val.valuationSubring.comap (φ : E →+* L))
    (fun c => w.w000389.1 (φ.commutes c ▸ w.w133803 c : w.w961495 (φ (algebraMap k E c)) 0)) fun h0 => by
      have := v328050 φ
      simpa using (w.v364476 (inv_ne_zero w.w366030)).1 (w.w000389.2 (v830809
        (R := φ.fieldRange) w.val.valuationSubring (fun ⟨_, r, hr⟩ => hr ▸ h0.ge (trivial : r ∈ ⊤))
          (IsIntegral.of_finite _ _)))
  have h1 : ∀ u, w.w961495 (φ u) 0 ↔ v.w961495 u 0 := fun u => w.w000389.trans (w573381 u)
  have h2 := (h1 v.w405995⁻¹).not.2 (by simp [v.w520643, v.w366030])
  rw [w.w520643, not_or, map_inv₀, w.w926864] at h2
  refine ⟨(v, (w.v121985 (φ v.w405995)).toNat), by omega, fun u => ?_⟩
  rw [Int.toNat_of_nonneg (by omega)]
  exact v.w589085 (φ : E →+* L) w (fun u => (h1 u).2) u


def v163401 (φ : E →ₐ[k] L) (w : w877358 k L) : w877358 k E := (w242266 φ w).choose.1
def v498322 (φ : E →ₐ[k] L) (w : w877358 k L) : ℕ := (w242266 φ w).choose.2

theorem w744465 (φ : E →ₐ[k] L) (w : w877358 k L) : 0 < v498322 φ w := (w242266 φ w).choose_spec.1
theorem w732177 (φ : E →ₐ[k] L) (w : w877358 k L) (u : E) : w.v121985 (φ u) = v498322 φ w * (v163401 φ w).v121985 u :=
  (w242266 φ w).choose_spec.2 u

theorem w369757 (φ : E →ₐ[k] L) (w : w877358 k L) (u : E) (n : ℤ) :
    w.w961495 (φ u) (v498322 φ w * n) ↔ (v163401 φ w).w961495 u n := by
  rw [w877358.w520643, w877358.w520643, w732177, map_eq_zero,
    mul_le_mul_iff_right₀ (by exact_mod_cast w744465 φ w)]

theorem w774954 (φ : E →ₐ[k] L) (w : w877358 k L) (u : E) : w.w961495 (φ u) 1 ↔ (v163401 φ w).w961495 u 1 := by
  rw [w877358.w520643, w877358.w520643, w732177, map_eq_zero]
  exact or_congr_right (mul_pos_iff_of_pos_left (α := ℤ) (by exact_mod_cast w744465 φ w))

theorem w514457 (φ : E →ₐ[k] L) (w : w877358 k L) (u : E) : w.w961495 (φ u) 0 ↔ (v163401 φ w).w961495 u 0 := by
  simpa using w369757 φ w u 0
theorem w113080 (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) (w : w877358 k M) : v163401 (ψ.comp φ) w = v163401 φ (v163401 ψ w) := w877358.v561332 fun u hu =>
  (w514457 φ _ u).1 ((w514457 ψ w _).1 ((w514457 (ψ.comp φ) w u).2 hu))

theorem w295117 (φ : E →ₐ[k] L) : FiniteDimensional φ.fieldRange L := v328050 φ

theorem w470525 (φ : E →ₐ[k] L) : 0 < v857391 φ := by
  have := v328050 φ
  exact Module.finrank_pos


open IsDedekindDomain in
theorem w649948 (φ : E →ₐ[k] L) {R : Type} [CommRing R] [IsDedekindDomain R] [Algebra R E]
    [IsFractionRing R E] (h : ∀ c : k, algebraMap k E c ∈ (algebraMap R E).range)
    (p : HeightOneSpectrum R) : ∃ T : Finset (w877358 k L),
      (∀ w, w ∈ T ↔ v163401 φ w = v404666 h p) ∧ ∑ w ∈ T, v498322 φ w = v857391 φ := by
  classical
  let _ : Algebra E L := (φ : E →+* L).toAlgebra
  let _ : Algebra R L := ((φ : E →+* L).comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R E L := .of_algebraMap_eq fun _ => rfl
  have hr : Module.finrank E L = v857391 φ := Algebra.finrank_eq_of_equiv_equiv
    (AlgEquiv.ofInjectiveField φ).toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  have : FiniteDimensional E L := Module.finite_of_finrank_pos (hr ▸ w470525 φ)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have := integralClosure.isDedekindDomain R E L
  have := integralClosure.isFractionRing_of_finite_extension (A := R) E L
  have := IsIntegralClosure.finite R E L (integralClosure R L)
  have : FaithfulSMul R (integralClosure R L) := (faithfulSMul_iff_algebraMap_injective _ _).2
    fun a b e => IsFractionRing.injective R E (φ.injective (congrArg Subtype.val e))
  have hc : ∀ c : k, ∃ r : R, algebraMap R L r = algebraMap k L c := fun c =>
    let ⟨r, hr⟩ := h c; ⟨r, (congrArg φ hr).trans (φ.commutes c)⟩
  have h' : ∀ c : k, algebraMap k L c ∈ (algebraMap (integralClosure R L) L).range := fun c =>
    let ⟨r, hr⟩ := hc c; ⟨algebraMap R _ r, hr⟩
  have hm : ∀ (P : HeightOneSpectrum (integralClosure R L)) s,
      (v404666 h' P).w961495 (algebraMap _ L s) 1 ↔ s ∈ P.asIdeal := fun P s =>
    (w877358.w263539 _).trans (P.valuation_lt_one_iff_mem s)
  have := p.isMaximal
  have hP := fun P => IsDedekindDomain.mem_primesOverFinset_iff p.ne_bot (integralClosure R L) (P := P)
  let f : IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L) →
      HeightOneSpectrum (integralClosure R L) := fun P =>
    ⟨P, ((hP P).1 P.2).1, Ideal.ne_bot_of_mem_primesOver p.ne_bot ((hP P).1 P.2)⟩
  have key : ∀ P, v163401 φ (v404666 h' (f P)) = v404666 h p ∧ v498322 φ (v404666 h' (f P)) =
      p.asIdeal.ramificationIdx' P.1 * p.asIdeal.inertiaDeg' P.1 := fun P => by
    have : (f P).asIdeal.LiesOver p.asIdeal := ((hP P).1 P.2).2
    have h1 : ∀ u, (v404666 h' (f P)).v121985 (φ u) =
        p.asIdeal.ramificationIdx' P.1 * (v404666 h p).v121985 u := fun u => by
      change -log ((f P).valuation L (algebraMap E L u)) = _ * -log (p.valuation E u)
      rw [← p.valuation_liesOver L (f P) u, log_pow, nsmul_eq_mul, mul_neg]
    have h2 : v163401 φ (v404666 h' (f P)) = v404666 h p := (w877358.v561332 fun u hu =>
      (w514457 φ _ u).1 ((w877358.w520643 _).2 (((w877358.w520643 _).1 hu).imp (by simp)
        fun h0 => by rw [h1]; positivity))).symm
    have h3 : p.asIdeal.inertiaDeg' (f P).asIdeal = 1 := by
      rw [Ideal.inertiaDeg'_algebraMap]
      refine ((LinearEquiv.ofBijective (Algebra.linearMap _ _) ⟨FaithfulSMul.algebraMap_injective _ _,
        fun x => ?_⟩).finrank_eq.symm).trans (Module.finrank_self _)
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨c, hs⟩ := (v404666 h' (f P)).w280025
        ((w877358.w000389 _).2 ((f P).valuation_le_one s))
      obtain ⟨r, hr⟩ := hc c
      rw [← hr] at hs
      exact ⟨Ideal.Quotient.mk _ r, (Ideal.Quotient.eq.2 ((hm _ (s - algebraMap R _ r)).1 hs)).symm⟩
    have h4 := (w732177 φ _ _).symm.trans (h1 (v404666 h p).w405995)
    rw [h2] at h4
    exact ⟨h2, by rw [h3]; simpa using h4⟩
  refine ⟨Finset.univ.image fun P => v404666 h' (f P), fun w => ⟨fun hw => ?_, fun hw => ?_⟩, ?_⟩
  · obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    exact (key P).1
  · obtain ⟨P, rfl⟩ := w.w255450 h' fun b => w.w000389.2 (v830809 w.val.valuationSubring
      (fun r : R => w.w000389.1 ((w514457 φ w (algebraMap R E r)).2
        (hw ▸ (w877358.w000389 _).2 (p.valuation_le_one r)))) b.2)
    refine Finset.mem_image.2 ⟨⟨P.asIdeal, (hP _).2 ⟨P.isPrime, ⟨Ideal.ext fun r => ?_⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
    refine Iff.trans ?_ ((w774954 φ _ (algebraMap R E r)).symm.trans (hm P (algebraMap R _ r)))
    rw [hw, w877358.w263539]
    exact (p.valuation_lt_one_iff_mem r).symm
  · rw [Finset.sum_image fun P _ Q _ e => Subtype.ext (Ideal.ext fun s =>
      (hm (f P) s).symm.trans ((show v404666 h' (f P) = v404666 h' (f Q) from e) ▸ hm (f Q) s)), ← hr,
      ← Ideal.sum_ramification_inertia (integralClosure R L) E L p.ne_bot, ← Finset.sum_coe_sort
        (IsDedekindDomain.primesOverFinset p.asIdeal (integralClosure R L))]
    exact Finset.sum_congr rfl fun P _ => (key P).2

omit [CharZero k] [w030724 k Φ] in
theorem w877358.w865027 (v : w877358 k Φ) {u : Φ} (h : v.v121985 u ≠ 0) : Transcendental k u :=
  v941678.2 fun c e => h (by simp [e])

theorem w841226 (φ : E →ₐ[k] L) (v : w877358 k E) : ∃ T : Finset (w877358 k L),
    (∀ w, w ∈ T ↔ v163401 φ w = v) ∧ ∑ w ∈ T, v498322 φ w = v857391 φ := by
  obtain ⟨_, _, -⟩ := w071320 (v.w865027 (u := v.w405995) (by simp))
  obtain ⟨p, hp⟩ := v.w255450 (w509576 v.w405995) fun b =>
    v.w311891 (v.w520643.2 (by simp)) b.2
  simpa only [← hp] using w649948 φ (w509576 v.w405995) p

theorem w178913 (φ : E →ₐ[k] L) (v : w877358 k E) : {w | v163401 φ w = v}.Finite := let ⟨T, h, _⟩ := w841226 φ v; T.finite_toSet.subset fun w hw => (h w).2 hw


def v288850 (φ : E →ₐ[k] L) (v : w877358 k E) : Finset (w877358 k L) := (w178913 φ v).toFinset
@[simp] theorem w324934 {φ : E →ₐ[k] L} {v : w877358 k E} {w : w877358 k L} : w ∈ v288850 φ v ↔ v163401 φ w = v := by
  simp [v288850]

theorem w104825 (φ : E →ₐ[k] L) (v : w877358 k E) : ∑ w ∈ v288850 φ v, v498322 φ w = v857391 φ := by
  obtain ⟨T, h, h'⟩ := w841226 φ v
  rwa [show v288850 φ v = T from Finset.ext fun w => w324934.trans (h w).symm]

theorem w318696 (φ : E →ₐ[k] L) : Function.Surjective (v163401 φ) := fun v =>
  let ⟨w, hw, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((w104825 φ v).trans_ne (w470525 φ).ne')
  ⟨w, w324934.1 hw⟩


omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w326773 {t : Φ} (ht : Transcendental k t) (h : k⟮t⟯ = ⊤) : w030724 k Φ :=
  ⟨t, ht, h ▸ Module.finite_of_finrank_eq_succ IntermediateField.finrank_top⟩

open scoped algebraAdjoinAdjoin in
theorem w881394 (u : Φ) : ∃ T : Finset (w877358 k Φ),
    (∀ v, v ∈ T ↔ 0 < v.v121985 u) ∧ ∑ v ∈ T, v.v121985 u = v957260 k u := by
  by_cases hu : IsAlgebraic k u
  · refine ⟨∅, fun v => iff_of_false (by simp) fun h => v.w865027 h.ne' hu, ?_⟩
    rw [v957260, Module.finrank_of_not_finite fun h => ?_]
    · rfl
    obtain ⟨t, ht, -⟩ := w030724.out (k := k) (Φ := Φ)
    have := adjoin.finiteDimensional hu.isIntegral
    have := Module.Finite.trans (R := k) k⟮u⟯ Φ
    exact ht (IsAlgebraic.of_finite k t)
  have : w030724 k k⟮u⟯ := w326773 (t := AdjoinSimple.gen k u) (fun h => hu h.algebraMap)
    (lift_injective k⟮u⟯ ((lift_adjoin_simple k k⟮u⟯ _).trans (lift_top k k⟮u⟯).symm))
  have := w390921 (k := k) u
  let x : Algebra.adjoin k {u} := ⟨u, Algebra.self_mem_adjoin_singleton k u⟩
  have hx : Prime x := by
    convert (MulEquiv.prime_iff (Polynomial.algEquivOfTranscendental k u hu)).2 Polynomial.prime_X
    exact (Polynomial.aeval_X x).symm
  let p : IsDedekindDomain.HeightOneSpectrum (Algebra.adjoin k {u}) :=
    ⟨Ideal.span {x}, (Ideal.span_singleton_prime hx.ne_zero).2 hx, by simpa using hx.ne_zero⟩
  have h : ∀ c : k, algebraMap k k⟮u⟯ c ∈ (algebraMap (Algebra.adjoin k {u}) k⟮u⟯).range :=
    fun c => ⟨algebraMap k _ c, rfl⟩
  obtain ⟨T, h1, h2⟩ := w649948 k⟮u⟯.val h p
  have h3 : ∀ v ∈ T, v.v121985 u = v498322 k⟮u⟯.val v := fun v w573381 => by
    refine (w732177 k⟮u⟯.val v (algebraMap _ _ x)).trans ?_
    rw [(h1 v).1 w573381, w877358.v121985, show (v404666 h p).val (algebraMap _ _ x) = _ from
      (p.valuation_of_algebraMap x).trans (p.intValuation_singleton hx.ne_zero rfl)]
    simp
  refine ⟨T, fun v => ⟨fun w573381 => h3 v w573381 ▸ Nat.cast_pos.2 (w744465 _ v), fun w573381 => (h1 v).2 ?_⟩, by
    rw [Finset.sum_congr rfl h3, ← Nat.cast_sum, h2, v857391, fieldRange_val, v957260]⟩
  obtain ⟨P, hP⟩ := (v163401 k⟮u⟯.val v).w255450 h fun b => (w514457 _ v _).1
    (v.w311891 (v.w520643.2 (Or.inr w573381.le)) (isIntegral_algebraMap (x := b)))
  have h4 := (w774954 k⟮u⟯.val v (algebraMap _ _ x)).1 (v.w520643.2 (Or.inr w573381))
  rw [hP, w877358.w263539] at h4
  rw [hP, IsDedekindDomain.HeightOneSpectrum.ext (p.isMaximal.eq_of_le P.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).2 ((P.valuation_lt_one_iff_mem x).1 h4)))]

theorem w113498 (u : Φ) : {v : w877358 k Φ | v.v121985 u ≠ 0}.Finite := by
  obtain ⟨T, h, -⟩ := w881394 (k := k) u
  obtain ⟨T', h', -⟩ := w881394 (k := k) u⁻¹
  refine (T.finite_toSet.union T'.finite_toSet).subset fun v w573381 => ?_
  simpa [h, h'] using (lt_or_gt_of_ne w573381).symm

theorem w084647 (u : Φ) : ∑ᶠ v : w877358 k Φ, max (v.v121985 u) 0 = v957260 k u := by
  obtain ⟨T, h, h'⟩ := w881394 (k := k) u
  rw [finsum_eq_sum_of_support_subset (s := T) _ fun v w573381 => (h v).2 (by simpa using w573381), ← h']
  exact Finset.sum_congr rfl fun v w573381 => max_eq_left ((h v).1 w573381).le

theorem w710257 (u : Φ) : ∑ᶠ v : w877358 k Φ, max (-v.v121985 u) 0 = v957260 k u := by
  have h : ∀ u : Φ, k⟮u⁻¹⟯ ≤ k⟮u⟯ := fun u =>
    adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u))
  have h1 := w084647 (k := k) u⁻¹
  rw [v957260, le_antisymm (h u) (by simpa using h u⁻¹)] at h1
  simpa only [w877358.w926864, v957260] using h1

theorem w710500 (u : Φ) : Function.HasFiniteSupport fun v : w877358 k Φ => max (v.v121985 u) 0 :=
  (w113498 u).subset fun v w573381 h => w573381 (by simp [h])
theorem w070251 (u : Φ) : Function.HasFiniteSupport fun v : w877358 k Φ => max (-v.v121985 u) 0 :=
  (w113498 u).subset fun v w573381 h => w573381 (by simp [h])
theorem w833213 (u : Φ) : ∑ᶠ v : w877358 k Φ, v.v121985 u = 0 := by
  rw [← sub_self (v957260 k u : ℤ)]
  nth_rw 1 [← w084647]
  rw [← w710257, ← finsum_sub_distrib (w710500 u) (w070251 u)]
  exact finsum_congr fun v => by omega


variable {ι : Type} [Fintype ι]
omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w877358.w403476 (v : w877358 k Φ) (y : ι → Φ) (i : ι) : v.w961495 (y i) (v.w723818 y) := by
  rw [w877358.w961495, w877358.w723818, neg_neg]
  exact (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ i)).trans le_exp_log

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w877358.w792584 (v : w877358 k Φ) {y : ι → Φ} (hy : y ≠ 0) : ∃ i, y i ≠ 0 ∧ v.v121985 (y i) = v.w723818 y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ ⟨j, Finset.mem_univ j⟩ fun i => v.val (y i)
  refine ⟨i, fun h => hj ?_, by rw [w877358.w723818, hi, w877358.v121985]⟩
  simpa [h] using (Finset.le_sup (f := fun i => v.val (y i)) (Finset.mem_univ j)).trans_eq hi

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w877358.w951896 (v : w877358 k Φ) {y : ι → Φ} (hy : y ≠ 0) {c : Φ} (hc : c ≠ 0) :
    v.w723818 (c • y) = v.v121985 c + v.w723818 y := by
  obtain ⟨i, h1, h2⟩ := v.w792584 hy
  obtain ⟨j, h3, h4⟩ := v.w792584 (smul_ne_zero hc hy)
  have h5 := (v.v364476 (mul_ne_zero hc h1)).1 (v.w403476 (c • y) i)
  have w911673 := (v.v364476 h3).1 ((v.w271392 c).mul (v.w403476 y j))
  rw [v.v232594 hc h1] at h5
  omega

omit [IsAlgClosed k] [CharZero k] [w030724 k Φ] in
theorem w504514 (v : w877358 k Φ) : v.w723818 (0 : ι → Φ) = 0 := by
  rw [w877358.w723818, (Finset.sup_eq_bot_iff (fun i => v.val ((0 : ι → Φ) i)) _).2
    fun i _ => map_zero v.val]
  rfl
theorem w054421 (y : ι → Φ) : {v : w877358 k Φ | v.w723818 y ≠ 0}.Finite := by
  by_cases hy : y = 0
  · simp [hy, w504514]
  exact (Set.finite_iUnion fun i => w113498 (y i)).subset fun v w573381 =>
    let ⟨i, _, h⟩ := v.w792584 hy; Set.mem_iUnion.2 ⟨i, h.trans_ne w573381⟩

theorem w547802 (y : ι → Φ) (c : Φ) : Function.HasFiniteSupport fun v : w877358 k Φ => v.v121985 c - v.w723818 y :=
  ((w113498 c).union (w054421 y)).subset (Function.support_sub _ _)
theorem w417183 (y : ι → Φ) (c : Φ) : ht k y = ∑ᶠ v : w877358 k Φ, (v.v121985 c - v.w723818 y) := by
  rw [finsum_sub_distrib (w113498 c) (w054421 y), w833213, ht, finsum_neg_distrib, zero_sub]
theorem w884450 (y : ι → Φ) {c : Φ} (hc : c ≠ 0) : ht k (c • y) = ht k y := by
  by_cases hy : y = 0
  · simp [hy]
  rw [w417183 _ c, ht]
  exact finsum_congr fun v => by rw [v.w951896 hy hc]; ring

theorem w552000 (y : ι → Φ) : 0 ≤ ht k y := by
  by_cases hy : y = 0
  · simp [hy, ht, w504514]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact w417183 (k := k) y (y i) ▸ finsum_nonneg fun v => sub_nonneg.2 ((v.v364476 hi).1 (v.w403476 y i))

theorem w561554 (φ : E →ₐ[k] L) {f : w877358 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    Function.HasFiniteSupport fun w => v498322 φ w * f (v163401 φ w) :=
  (Set.Finite.preimage' hf fun v _ => w178913 φ v).subset fun _ hw => right_ne_zero_of_mul hw
theorem w982783 (φ : E →ₐ[k] L) {f : w877358 k E → ℤ} (hf : Function.HasFiniteSupport f) :
    ∑ᶠ w, v498322 φ w * f (v163401 φ w) = v857391 φ * ∑ᶠ v, f v := by
  classical
  rw [finsum_eq_sum f hf, finsum_eq_sum_of_support_subset (s := hf.toFinset.biUnion (v288850 φ)) _
    fun w hw => Finset.mem_biUnion.2 ⟨_, hf.mem_toFinset.2 (right_ne_zero_of_mul hw), w324934.2 rfl⟩,
    Finset.sum_biUnion fun v _ v' _ h =>
      Finset.disjoint_left.2 fun w h1 h2 => h ((w324934.1 h1).symm.trans (w324934.1 h2)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← w104825 φ v, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun w hw => by rw [w324934.1 hw]
theorem w034755 {y : ι → Φ} {u : Φ} {j : ι}
    (h : u ≠ 0 → y j ≠ 0 ∧ ∀ v : w877358 k Φ, v.v121985 u < 0 → v.w723818 y ≤ v.v121985 (y j) + v.v121985 u) :
    (v957260 k u : ℤ) ≤ ht k y := by
  rw [← w710257]
  by_cases hu : u = 0
  · simpa [hu] using w552000 y
  rw [w417183 _ (y j)]
  refine finsum_le_finsum (w070251 u) (w547802 _ _) fun v => ?_
  have := (h hu).2 v
  have := (v.v364476 (h hu).1).1 (v.w403476 y j)
  simp only
  omega
theorem w388556 (φ : E →ₐ[k] L) (y : ι → E) : ht k (fun i => φ (y i)) = v857391 φ * ht k y := by
  by_cases hy : y = 0
  · rw [hy, show (fun i => φ ((0 : ι → E) i)) = 0 from funext fun _ => map_zero φ]
    simp [ht, w504514]
  rw [ht, ht, ← w982783 φ ((w054421 y).subset fun v w573381 => neg_ne_zero.1 w573381)]
  refine finsum_congr fun w => ?_
  obtain ⟨i, h1, h2⟩ := (v163401 φ w).w792584 hy
  obtain ⟨j, h3, h4⟩ := w.w792584 (y := fun i => φ (y i)) fun h => h1 (by simpa using congrFun h i)
  have h5 := (w.v364476 ((map_ne_zero φ).2 h1)).1 (w.w403476 (fun i => φ (y i)) i)
  have w911673 := (w.v364476 h3).1 ((w369757 φ w _ _).2 ((v163401 φ w).w403476 y j))
  rw [w732177, h2] at h5
  linarith

theorem w586038 (y : ι → Φ) (i j : ι) : (v957260 k (y i / y j) : ℤ) ≤ ht k y := w034755 fun h =>
  let ⟨hi, hj⟩ := div_ne_zero_iff.1 h
  ⟨hj, fun v _ => by simpa [v.w620740 hi hj] using (v.v364476 hi).1 (v.w403476 y i)⟩

theorem w263269 (y : ι → Φ) {j : ι} (hj : y j ≠ 0) : ht k y ≤ ∑ i, (v957260 k (y i / y j) : ℤ) := by
  simp only [← w710257]
  rw [w417183 _ (y j), sum_finsum_comm _ _ fun i _ => w070251 (y i / y j)]
  refine finsum_le_finsum (w547802 _ _) ((Set.finite_iUnion fun i => w070251 (y i / y j)).subset
    fun v w573381 => let ⟨i, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero w573381; Set.mem_iUnion.2 ⟨i, h⟩)
    fun v => ?_
  obtain ⟨i, h1, h2⟩ := v.w792584 (y := y) fun h => hj (congrFun h j)
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => max (-v.v121985 (y i / y j)) 0)
    (fun _ _ => le_max_right _ _) (Finset.mem_univ i))
  simp [v.w620740 h1 hj, h2]

theorem w026949 {n : ℕ} (a : Fin (n + 1) → Φ) (ha : a ≠ 0) (u : Φ) (h : ∑ i, a i * u ^ (i : ℕ) = 0) :
    (v957260 k u : ℤ) ≤ ht k a := by
  classical
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ.filter (a · ≠ 0)) id
    (let ⟨i, hi⟩ := Function.ne_iff.1 ha; ⟨i, by simpa using hi⟩)
  have a0 := (Finset.mem_filter.1 hj).2
  refine w034755 fun hu => ⟨a0, fun v w573381 => ?_⟩
  have h1 : v.w961495 (a j * u ^ (j : ℕ)) (v.w723818 a + ((j : ℕ) - 1) * v.v121985 u) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), add_eq_zero_iff_eq_neg] at h
    refine h ▸ (w877358.w961495.v078602 fun i hi => ?_).v480196
    by_cases h0 : a i = 0
    · simp [h0]
    have : (i : ℕ) < j := lt_of_le_of_ne (α := Fin (n + 1)) (hmax i (by simpa using h0))
      (Finset.ne_of_mem_erase hi)
    exact ((v.w403476 a i).mul ((v.w271392 u).pow i)).mono
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right (by omega) w573381.le))
  rw [v.v364476 (mul_ne_zero a0 (pow_ne_zero _ hu)), v.v232594 a0 (pow_ne_zero _ hu), v.v182947] at h1
  linarith

theorem w355744 (y : ι → Φ) {b : ι} (hb : y b = 1) : ∃ c : ι → k,
    (∀ v : w877358 k Φ, v.w723818 y = min (v.v121985 (∑ i, c i • y i)) 0) ∧ (v957260 k (∑ i, c i • y i) : ℤ) = ht k y := by
  classical
  have := (w054421 (k := k) y).to_subtype
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun v : {v : w877358 k Φ | v.w723818 y ≠ 0} => (⟨⟨⟨{u | v.1.w961495 u (v.1.w723818 y + 1)}, w877358.w961495.add⟩,
      v.1.w874764 _⟩, fun c _ h => h.smul c⟩ : Submodule k Φ).comap (Fintype.linearCombination k y))
    fun v h => by
      obtain ⟨i, h1, h2⟩ := v.1.w792584 (y := y) fun h => by simpa [hb] using congrFun h b
      have h3 : v.1.w961495 (Fintype.linearCombination k y (Pi.single i 1)) _ := h.ge trivial
      rw [Fintype.linearCombination_apply_single, one_smul, v.1.v364476 h1] at h3
      omega
  have key : ∀ v : w877358 k Φ, v.w723818 y = min (v.v121985 (∑ i, c i • y i)) 0 := fun v => by
    have h1 := v.w520643.1 (w877358.w961495.v078602 (s := Finset.univ) fun i _ => (v.w403476 y i).smul (c i))
    have h2 : v.w723818 y ≤ 0 := by simpa [hb, v.w520643] using v.w403476 y b
    by_cases h : v.w723818 y = 0
    · rcases h1 with h1 | h1
      · simp [h, h1]
      · omega
    · have h3 : ¬ v.w961495 (∑ i, c i • y i) (v.w723818 y + 1) := hc ⟨v, h⟩
      rw [v.w520643, not_or] at h3
      have := h1.resolve_left h3.1
      omega
  exact ⟨c, key, (w710257 _).symm.trans (finsum_congr fun v => by rw [key]; omega)⟩


end
end E291425
