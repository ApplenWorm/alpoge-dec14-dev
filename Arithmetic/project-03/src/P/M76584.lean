module
public import P.M57245
public import P.M65004
public import P.M36059

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable [IsAlgClosed k] [w523590 k L] [IsAlgClosed w091031] [w523590 w091031 w084172]

variable {t f : L}

private theorem w446703 {K M : Type} [Field K] [Field M] [Algebra K M] (P : v921748 K M) {x : M}
    (hx : P.1 x ≤ 1) (q : K[X]) : P.1 (aeval x q) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine P.1.map_sum_le fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_one' ?_ (pow_le_one' hx _)
  rcases eq_or_ne (q.coeff i) 0 with h | h
  · simp [h]
  · exact (P.2.2 _ h).le

private theorem w094447 {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation K Γ) {q : K[X]} (hq : q.Monic) (hc : ∀ i, v (q.coeff i) ≤ 1) {y : K} (hy : q.eval y = 0) :
    v y ≤ 1 := by
  have hl : q ∈ lifts v.integer.subtype := (lifts_iff_coeff_lifts q).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨q', hq', -, hm⟩ := lifts_and_natDegree_eq_and_monic hl hq
  refine (Valuation.integer.integers v).mem_of_integral ⟨q', hm, ?_⟩
  rw [← hy, ← hq', eval_map]
  rfl

private theorem w272621 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (x y : B)
    (G : A[X][X]) : aevalAeval x y G = (G.map (aeval x : A[X] →ₐ[A] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : A[X][X] →ₐ[A] B) : A[X][X] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : A[X] →ₐ[A] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : A[X][X] →+* B => φ G) h

omit [IsAlgClosed w091031] in
theorem w595652.w153105 (ht : R.w595652 t) (hf : f ∈ w557198 k t) (hW : f ∈ R.W) :
    ∃ p : R.w946951[X][X], p.Monic ∧ aevalAeval t f p = 0 := by
  classical
  have w592256 : Transcendental k t := w133170 ht.transcendental
  obtain ⟨n, y, hy⟩ := ht.w631965
  let _ : Algebra k[X] L := (aeval t : k[X] →ₐ[k] L).toRingHom.toAlgebra
  let _ : Algebra k[X] k⟮t⟯ := (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom.toAlgebra
  have : IsScalarTower k[X] k⟮t⟯ L := IsScalarTower.of_algebraMap_eq fun q => by
    change aeval t q = algebraMap k⟮t⟯ L (aeval (AdjoinSimple.gen k t) q)
    rw [← aeval_algebraMap_apply]
    rfl
  have : IsFractionRing k[X] k⟮t⟯ :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors k[X])
      (AlgEquiv.ofRingEquiv (f := (RatFunc.algEquivOfTranscendental t w592256).toRingEquiv) fun q => by
        change RatFunc.algEquivOfTranscendental t w592256 (algebraMap k[X] (RatFunc k) q) = _
        rw [RatFunc.algEquivOfTranscendental_algebraMap]
        rfl)
  have hint : IsIntegral k[X] f := by
    let A : Subalgebra k L := (aeval t : k[X] →ₐ[k] L).range
    have htA : t ∈ A := ⟨X, aeval_X t⟩
    obtain ⟨q, hqm, hq⟩ := w842835 A (fun P hP => hf P (hP t htA)) ⟨t, htA, w592256⟩
    let φ : k[X] →+* A := ((aeval t : k[X] →ₐ[k] L).rangeRestrict : k[X] →+* A)
    have hl : q ∈ lifts φ := (lifts_iff_coeff_lifts q).2 fun i =>
      (aeval t : k[X] →ₐ[k] L).rangeRestrict_surjective (q.coeff i)
    obtain ⟨q', w100917, -, w102487⟩ := lifts_and_natDegree_eq_and_monic hl hqm
    refine ⟨q', w102487, ?_⟩
    rw [← w100917, eval₂_map] at hq
    exact hq
  have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions' k⟮t⟯ hint
  have hcoeff : ∀ i j, ((minpoly k[X] f).coeff i).coeff j ∈ R.w946951 := fun i j => by
    have h1 := hy.w691509 hW i
    rw [w159613, coeff_map] at h1
    have h2 : ((algebraMap k[X] k⟮t⟯ ((minpoly k[X] f).coeff i) : k⟮t⟯) : L) =
        aeval t ((minpoly k[X] f).coeff i) := (IsScalarTower.algebraMap_apply k[X] k⟮t⟯ L _).symm
    rw [h2] at h1
    exact ValuationSubring.mem_comap.mpr (w800039.mpr
      (((w042951 ht.transcendental _).1 j).trans (w800039.mp h1)))
  have hl : minpoly k[X] f ∈ lifts (mapRingHom (algebraMap R.w946951 k)) :=
    (lifts_iff_coeff_lifts _).2 fun i => by
      obtain ⟨c, hc, -⟩ := w812934 (hcoeff i)
      exact ⟨c, hc⟩
  obtain ⟨p, w187270, -, w527694⟩ := lifts_and_natDegree_eq_and_monic hl (minpoly.monic hint)
  refine ⟨p, w527694, ?_⟩
  have hE : ((aevalAeval t f : R.w946951[X][X] →ₐ[R.w946951] L) : R.w946951[X][X] →+* L) =
      (eval₂RingHom (algebraMap k[X] L) f).comp (mapRingHom (mapRingHom (algebraMap R.w946951 k))) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply, coe_mapRingHom, map_C, coe_eval₂RingHom,
        eval₂_C]
      change _ = aeval t _
      rw [aeval_map_algebraMap]
    · simp
  have h3 := congrArg (fun φ : R.w946951[X][X] →+* L => φ p) hE
  simp only [RingHom.coe_coe, RingHom.comp_apply, coe_mapRingHom, coe_eval₂RingHom] at h3
  rw [h3, w187270, ← aeval_def, minpoly.aeval]

omit [IsAlgClosed w091031] in
theorem w595652.w963770 (ht : R.w595652 t) (hf : f ∈ w557198 k t) :
    R.v711957 f ∈ w557198 w091031 (R.v711957 t) := by
  by_cases hW : f ∈ R.W
  · obtain ⟨p, w527694, hp⟩ := ht.w153105 hf hW
    have h := (w296701 ht.mem hW p).2
    rw [hp, w466770] at h
    intro P hP
    rw [w272621] at h
    refine w094447 P.1 ((w527694.map _).map _) (fun i => ?_) h.symm
    rw [coeff_map]
    exact w446703 P hP _
  · rw [w162003 hW]
    exact zero_mem _

omit [IsAlgClosed w091031] in
theorem w595652.w047497 (ht : R.w595652 t) (hf : f ∈ w557198 k t) (hW : f ∈ R.W) {P : v921748 k L}
    (hP : P.1 t ≤ 1) (w573381 : P.ev t ∈ R.w946951) : P.ev f ∈ R.w946951 := by
  obtain ⟨p, w527694, hp⟩ := ht.w153105 hf hW
  obtain ⟨φ, hφ⟩ := P.w465004
  let ι : k →+* P.1.valuationSubring :=
    (algebraMap k L).codRestrict P.1.valuationSubring fun a => (Valuation.mem_valuationSubring_iff _ _).2 (by
      rcases eq_or_ne a 0 with rfl | h
      · simp
      · exact (P.2.2 a h).le)
  have w028548 : ∀ a, φ (ι a) = a := fun a => (hφ _).trans (P.w362701 (by simp [ι]))
  let a : R.w946951 := ⟨P.ev t, w573381⟩
  let E : R.w946951[X][X] →+* P.1.valuationSubring :=
    eval₂RingHom (eval₂RingHom (ι.comp R.w946951.subtype) ⟨t, hP⟩) ⟨f, hf P hP⟩
  have hE : ∀ u, (E u : L) = aevalAeval t f u := by
    have h : P.1.valuationSubring.subtype.comp E =
        ((aevalAeval t f : R.w946951[X][X] →ₐ[R.w946951] L) : R.w946951[X][X] →+* L) := by
      refine ringHom_ext (fun b => ?_) (by simp [E])
      simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, RingHom.coe_coe, aevalAeval_C]
      rw [aeval_def, hom_eval₂]
      rfl
    exact fun u => congrArg (fun φ : R.w946951[X][X] →+* L => φ u) h
  have w730344 : φ.comp E = (eval₂RingHom (algebraMap R.w946951 k) (P.ev f)).comp (mapRingHom (evalRingHom a)) := by
    refine ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, E, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, coe_evalRingHom]
      rw [hom_eval₂]
      have hc : φ.comp (ι.comp R.w946951.subtype) = algebraMap R.w946951 k :=
        RingHom.ext fun c => w028548 c
      rw [hc, hφ]
      exact eval₂_at_apply (algebraMap R.w946951 k) a
    · simp [E, hφ]
  have h0 : eval₂ (algebraMap R.w946951 k) (P.ev f) (p.map (evalRingHom a)) = 0 := by
    have h := congrArg (fun g : R.w946951[X][X] →+* k => g p) w730344
    simp only [RingHom.comp_apply, coe_eval₂RingHom, coe_mapRingHom] at h
    rw [← h, hφ, hE, hp]
    exact P.w362701 (by simp)
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨_, w527694.map _, h0⟩
  rw [← hb]
  exact b.2

end v760493

end w439130.w250134
