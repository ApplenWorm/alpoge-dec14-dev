module
public import P.M26827
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Localization.Module

@[expose] public section
noncomputable section

namespace w439130.w843312
open Polynomial IntermediateField

namespace w397707

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev w723548 (k : Type) [Field k] : Ideal k[X] := Ideal.span {X}

instance w326795 : (w723548 k).IsPrime :=
  (Ideal.span_singleton_prime X_ne_zero).mpr prime_X

abbrev w570932 (k : Type) [Field k] := Localization.AtPrime (w723548 k)

instance w304463 : IsDiscreteValuationRing (w570932 k) :=
  IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain k[X] (P := w723548 k) (by simp [w723548]) _

theorem v172395 {q : k[X]} : q ∈ (w723548 k).primeCompl ↔ q.coeff 0 ≠ 0 := by
  rw [Ideal.mem_primeCompl_iff, w723548, Ideal.mem_span_singleton, X_dvd_iff]

theorem w872284 {q : k[X]} (hq : q ∈ (w723548 k).primeCompl) : q ≠ 0 := by
  rintro rfl
  exact v172395.mp hq (coeff_zero _)

theorem w367642 {x : K} (hx : x ≠ 0) {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    aeval x⁻¹ (reflect N p) * x ^ N = aeval x p := by
  let _ := invertibleOfNonzero hx
  simpa only [aeval_def, invOf_eq_inv] using eval₂_reflect_mul_pow (algebraMap k K) x N p hp

theorem w892455 (N : ℕ) (p : k[X]) : (reflect N p).coeff 0 = p.coeff N := by
  rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]

theorem w785686 (N : ℕ) (p : k[X]) : (reflect N p).coeff N = p.coeff 0 := by
  rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]

theorem w241421 {N : ℕ} {p : k[X]} (hp : p.natDegree ≤ N) :
    (reflect N p).natDegree ≤ N :=
  natDegree_reflect_le.trans (max_le le_rfl hp)

theorem w950542 {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

theorem w129262 {t : K} (ht : Transcendental k t) : Transcendental k t⁻¹ := by
  rintro ⟨q, w190203, hq⟩
  have w846707 := w950542 ht
  apply ht
  refine ⟨reflect q.natDegree q, by rwa [Ne, reflect_eq_zero_iff], ?_⟩
  have h := w367642 (inv_ne_zero w846707) (le_refl q.natDegree)
  rw [inv_inv, hq] at h
  exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (inv_ne_zero w846707))

def w478499 (t : K) : k⟮t⟯ := (AdjoinSimple.gen k t)⁻¹

theorem w408898 (t : K) : (w478499 (k := k) t : K) = t⁻¹ := by
  simp [w478499]

theorem w612523 (t : K) (p : k[X]) : ((aeval (w478499 (k := k) t) p : k⟮t⟯) : K) = aeval t⁻¹ p := by
  rw [← w408898 (k := k) t]
  exact (aeval_algebraMap_apply K (w478499 (k := k) t) p).symm

theorem w129698 {t : K} (ht : Transcendental k t) (q : (w723548 k).primeCompl) :
    IsUnit (aeval (w478499 (k := k) t) (q : k[X])) := by
  rw [isUnit_iff_ne_zero]
  intro h
  have h' := congrArg (fun z : k⟮t⟯ => (z : K)) h
  simp only [w612523, ZeroMemClass.coe_zero] at h'
  exact w129262 ht ⟨q, w872284 q.2, h'⟩

def v045441 {t : K} (ht : Transcendental k t) : w570932 k →+* k⟮t⟯ :=
  IsLocalization.lift (M := (w723548 k).primeCompl) (g := (aeval (w478499 (k := k) t)).toRingHom)
    (w129698 ht)

def v341367 {t : K} (ht : Transcendental k t) : w570932 k →+* K :=
  (algebraMap k⟮t⟯ K).comp (v045441 ht)

@[instance_reducible]
def w159724 {t : K} (ht : Transcendental k t) : Algebra (w570932 k) k⟮t⟯ :=
  (v045441 ht).toAlgebra

theorem w319207 {t : K} (ht : Transcendental k t) (p : k[X]) (q : (w723548 k).primeCompl) :
    (v045441 ht (IsLocalization.mk' (w570932 k) p q) : K) = aeval t⁻¹ p / aeval t⁻¹ (q : k[X]) := by
  have hq := w129698 ht q
  have h : v045441 ht (IsLocalization.mk' _ p q) = aeval (w478499 (k := k) t) p / aeval (w478499 (k := k) t) (q : k[X]) := by
    rw [v045441, IsLocalization.lift_mk'_spec]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    field_simp [hq.ne_zero]
  rw [h, IntermediateField.coe_div, w612523, w612523]

theorem w098836 {t : K} (ht : Transcendental k t) (p : k[X]) :
    (v045441 ht (algebraMap k[X] (w570932 k) p) : K) = aeval t⁻¹ p := by
  rw [v045441, IsLocalization.lift_eq]
  exact w612523 t p

theorem w035084 {t : K} (ht : Transcendental k t) (c : k) :
    (v045441 ht (algebraMap k[X] (w570932 k) (C c)) : K) = algebraMap k K c := by
  rw [w098836, aeval_C]

theorem w127794 {t : K} (ht : Transcendental k t) (r : w570932 k) :
    ∃ a b : k[X], b ≠ 0 ∧ a.natDegree ≤ b.natDegree ∧ (v045441 ht r : K) = aeval t a / aeval t b := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (w723548 k).primeCompl r
  have w846707 := inv_ne_zero (w950542 ht)
  set N := max p.natDegree (q : k[X]).natDegree
  have w190203 : (reflect N (q : k[X])).coeff N ≠ 0 := by
    rw [w785686]
    exact v172395.mp q.2
  refine ⟨reflect N p, reflect N q, fun h => w190203 (by rw [h, coeff_zero]),
    (w241421 (le_max_left _ _)).trans (le_natDegree_of_ne_zero w190203), ?_⟩
  rw [w319207, ← w367642 w846707 (le_max_left _ _ : p.natDegree ≤ N),
    ← w367642 w846707 (le_max_right _ _ : (q : k[X]).natDegree ≤ N), inv_inv,
    mul_div_mul_right _ _ (pow_ne_zero _ w846707)]

theorem w013766 {t : K} (ht : Transcendental k t) {a b : k[X]} (hb : b ≠ 0)
    (hab : a.natDegree ≤ b.natDegree) :
    ∃ r : w570932 k, (v045441 ht r : K) = aeval t a / aeval t b := by
  have w846707 := w950542 ht
  have hq : reflect b.natDegree b ∈ (w723548 k).primeCompl := by
    rw [v172395, w892455]
    exact leadingCoeff_ne_zero.mpr hb
  refine ⟨IsLocalization.mk' _ (reflect b.natDegree a) ⟨_, hq⟩, ?_⟩
  rw [w319207, ← w367642 w846707 hab, ← w367642 w846707 le_rfl]
  exact (mul_div_mul_right _ _ (pow_ne_zero _ w846707)).symm

theorem w471486 {t : K} (ht : Transcendental k t) : Function.Injective (v045441 ht) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (w723548 k).primeCompl r
  have h := congrArg (fun z : k⟮t⟯ => (z : K)) hr
  simp only [w319207, ZeroMemClass.coe_zero, div_eq_zero_iff] at h
  have hp : p = 0 := by
    by_contra hp
    rcases h with h | h
    · exact w129262 ht ⟨p, hp, h⟩
    · exact w129262 ht ⟨q, w872284 q.2, h⟩
  rw [hp, IsLocalization.mk'_zero]

theorem v220271 {t : K} (ht : Transcendental k t) :
    letI := w159724 ht; IsFractionRing (w570932 k) k⟮t⟯ := by
  let _ := w159724 ht
  have w846707 := w950542 ht
  have : FaithfulSMul (w570932 k) k⟮t⟯ :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (w471486 ht)
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨p, q, hz⟩ := (mem_adjoin_simple_iff k (z : K)).mp z.2
  set N := max p.natDegree q.natDegree
  have hX : (X ^ N : k[X]) ≠ 0 := pow_ne_zero _ X_ne_zero
  obtain ⟨x, hx⟩ := w013766 ht (a := p) hX (by rw [natDegree_X_pow]; exact le_max_left _ _)
  obtain ⟨y, hy⟩ := w013766 ht (a := q) hX (by rw [natDegree_X_pow]; exact le_max_right _ _)
  refine ⟨x, y, Subtype.ext ?_⟩
  change (z : K) = (v045441 ht x : K) / (v045441 ht y : K) at *
  rw [hz, hx, hy, map_pow, aeval_X, div_div_div_cancel_right₀ (pow_ne_zero _ w846707)]

theorem v248178 (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    Algebra.IsAlgebraic k⟮t⟯ K := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) :=
    (algebraicIndependent_unique_type_iff.mpr ht).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [hK.trdeg]; simp)
  have h := hb.isAlgebraic_field
  rwa [Set.range_const] at h

theorem w430063 (hK : w106222 k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  have := v248178 hK ht
  have : Algebra.EssFiniteType k K := fg_top_iff.mp hK.fg
  have : Algebra.EssFiniteType k⟮t⟯ K := Algebra.EssFiniteType.of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem w713358 {V : ValuationSubring K} (hk : w358831 k K V) {y : K} (hy : y ∈ V) (p : k[X]) :
    aeval y p ∈ V := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def]
  exact mul_mem (hk _) (pow_mem hy _)

theorem w418721 {V : ValuationSubring K} (hk : w358831 k K V) {c : k} (hc : c ≠ 0) :
    V.valuation (algebraMap k K c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).mpr (hk c)
  have h2 := (V.valuation_le_one_iff _).mpr (hk c⁻¹)
  have w713276 : V.valuation (algebraMap k K c) ≠ 0 := by simp [hc]
  rw [map_inv₀, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr w713276)).mp h2)

theorem w466647 {t : K} (ht : Transcendental k t) {V : ValuationSubring K} (hk : w358831 k K V)
    (htV : t ∉ V) (r : w570932 k) : (v045441 ht r : K) ∈ V := by
  obtain ⟨p, q, rfl⟩ := IsLocalization.exists_mk'_eq (w723548 k).primeCompl r
  have hu : t⁻¹ ∈ V := (V.mem_or_inv_mem t).resolve_left htV
  have hvu : V.valuation t⁻¹ < 1 := by
    refine lt_of_le_of_ne ((V.valuation_le_one_iff _).mpr hu) fun h => htV ?_
    rw [← V.valuation_le_one_iff, ← inv_inv t, map_inv₀, h, inv_one]
  have hc := w418721 hk (v172395.mp q.2)
  have hq : V.valuation (aeval t⁻¹ (q : k[X])) = 1 := by
    rw [← divX_mul_X_add (q : k[X]), map_add, map_mul, aeval_X, aeval_C, add_comm,
      Valuation.map_add_eq_of_lt_left _ ?_, hc]
    rw [hc, map_mul]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr (w713358 hk hu _))).trans_lt hvu
  rw [w319207, div_eq_mul_inv]
  refine mul_mem (w713358 hk hu p) ?_
  rw [← V.valuation_le_one_iff, map_inv₀, hq, inv_one]

theorem w492563 (s : Set K) (x : K) :
    (∀ V : ValuationSubring K, s ⊆ V → x ∈ V) ↔ IsIntegral (Subring.closure s) x := by
  have h := congrArg (x ∈ ·) (iInf_valuationSubring_superset (s := s))
  simp only [eq_iff_iff, Subring.mem_iInf, Subtype.forall, Subalgebra.mem_toSubring,
    mem_integralClosure_iff] at h
  exact h

theorem w567178 {R : Type} [CommRing R] [Algebra R K]
    (hinj : Function.Injective (algebraMap R K)) (x : K) :
    IsIntegral (Subring.closure (Set.range (algebraMap R K))) x ↔ IsIntegral R x := by
  rw [← RingHom.coe_range, Subring.closure_eq]
  let e := RingEquiv.ofBijective (algebraMap R K).rangeRestrict
    ⟨fun a b h => hinj (congrArg Subtype.val h), (algebraMap R K).rangeRestrict_surjective⟩
  constructor
  · intro h
    exact IsIntegral.map_of_comp_eq e.symm.toRingHom (RingHom.id K)
      (RingHom.ext fun y => congrArg Subtype.val (e.apply_symm_apply y)) h
  · intro h
    exact IsIntegral.map_of_comp_eq (algebraMap R K).rangeRestrict (RingHom.id K) rfl h

theorem w483487 (hK : w106222 k K) {t : K} (ht : Transcendental k t)
    {V : ValuationSubring K} (hV : (k⟮t⟯ : Set K) ⊆ V) (y : K) : y ∈ V := by
  have := v248178 hK ht
  have hy : IsIntegral k⟮t⟯ y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  refine (w492563 _ y).mpr ?_ V hV
  exact IsIntegral.map_of_comp_eq
    ((algebraMap k⟮t⟯ K).codRestrict _ fun z => Subring.subset_closure z.2) (RingHom.id K) rfl hy

theorem w153305 {t : K} (ht : Transcendental k t) {V : ValuationSubring K}
    (hV : ∀ r, (v045441 ht r : K) ∈ V) (htV : t ∈ V) : (k⟮t⟯ : Set K) ⊆ V := by
  intro z hz
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff k z).mp hz
  have hk : w358831 k K V := fun c => by
    simpa only [w035084] using hV (algebraMap k[X] _ (C c))
  rw [div_eq_mul_inv]
  refine mul_mem (w713358 hk htV p) ?_
  by_cases hq : q = 0
  · simp [hq]
  · obtain ⟨r, hr⟩ := w013766 ht (a := 1) hq (by simp)
    rw [map_one, one_div] at hr
    exact hr ▸ hV r

theorem w100611 (hK : w106222 k K) {t : K} (ht : Transcendental k t) (x : K) :
    x ∈ w780280 k K t ↔ ∀ V : ValuationSubring K, Set.range (v341367 ht) ⊆ V → x ∈ V := by
  simp only [w780280, Set.mem_ofPred_eq]
  constructor
  · intro hx V hV
    have hV' : ∀ r, (v045441 ht r : K) ∈ V := fun r => hV ⟨r, rfl⟩
    by_cases htV : t ∈ V
    · exact w483487 hK ht (w153305 ht hV' htV) x
    · exact hx V (fun c => by simpa only [w035084] using hV' (algebraMap k[X] _ (C c))) htV
  · intro hx O hk w686547
    exact hx O (Set.range_subset_iff.mpr (w466647 ht hk w686547))

end w397707

open w397707 in
theorem w283501 : w397707 := by
  intro k K _ _ _ _ hK t ht
  let _ := w159724 ht
  let _ : Algebra (w570932 k) K := (v341367 ht).toAlgebra
  have : IsScalarTower (w570932 k) k⟮t⟯ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := v220271 ht
  have := w430063 hK ht
  have := v248178 hK ht
  have : Algebra.IsSeparable k⟮t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Module.IsTorsionFree (w570932 k) K := .trans_faithfulSMul (w570932 k) k⟮t⟯ K
  have : Module.Free (w570932 k) (integralClosure (w570932 k) K) :=
    IsIntegralClosure.module_free (w570932 k) k⟮t⟯ K _
  have : Module.Finite (w570932 k) (integralClosure (w570932 k) K) :=
    IsIntegralClosure.finite (w570932 k) k⟮t⟯ K _
  have : IsLocalization (Algebra.algebraMapSubmonoid (integralClosure (w570932 k) K)
      (nonZeroDivisors (w570932 k))) K :=
    IsIntegralClosure.isLocalization (w570932 k) k⟮t⟯ K _
  let b := (Module.Free.chooseBasis (w570932 k) (integralClosure (w570932 k) K)).reindex
    (Fintype.equivFin _)
  let w892533 := b.localizationLocalization k⟮t⟯ (nonZeroDivisors (w570932 k)) K
  have w791419 : ⇑w892533 = fun l => (b l : K) := funext fun l => b.localizationLocalization_apply _ _ _ l
  have hinj : Function.Injective (algebraMap (w570932 k) K) :=
    (algebraMap k⟮t⟯ K).injective.comp (w471486 ht)
  refine ⟨_, fun l => (b l : K), w791419 ▸ w892533.linearIndependent, w791419 ▸ w892533.span_eq, fun x => ?_⟩
  have hmem : x ∈ w780280 k K t ↔ x ∈ integralClosure (w570932 k) K := by
    rw [w100611 hK ht, w492563, mem_integralClosure_iff]
    exact w567178 hinj x
  rw [hmem]
  constructor
  · intro hx
    choose a c hc0 w795580 heq using fun l => w127794 ht (b.repr ⟨x, hx⟩ l)
    refine ⟨a, c, hc0, w795580, ?_⟩
    refine (congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)).symm.trans ?_
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, ← heq l]
    rfl
  · rintro ⟨a, c, hc0, w795580, rfl⟩
    refine sum_mem fun l _ => ?_
    obtain ⟨r, hr⟩ := w013766 ht (hc0 l) (w795580 l)
    rw [← hr]
    exact mul_mem (Subalgebra.algebraMap_mem _ r) (b l).2

end w439130.w843312
