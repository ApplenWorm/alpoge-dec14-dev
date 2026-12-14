module
public import P.M41288
public import P.M83310
public import Mathlib.RingTheory.Unramified.LocalRing

@[expose] public section

noncomputable section
namespace w439130.w843312
namespace w477040

open Polynomial IntermediateField IsLocalRing
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem v248178 (w592256 : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [w592256]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

theorem w125013 (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

theorem v805912 {t π : K} (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K)
    (hπ : Transcendental k π) : FiniteDimensional k⟮π⟯ K := by
  have := v248178 (w867230.w718093 t ht hfin) hπ
  have := w125013 (k := k) t
  have : Algebra.EssFiniteType k K := .comp k k⟮t⟯ K
  have : Algebra.EssFiniteType k⟮π⟯ K := .of_comp k k⟮π⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

variable (k) in
abbrev v746011 (O : ValuationSubring K) (π : K) : ValuationSubring k⟮π⟯ := O.comap (algebraMap k⟮π⟯ K)

variable (k) in
def w442223 (O : ValuationSubring K) (π : K) : v746011 k O π →+* O where
  toFun r := ⟨algebraMap k⟮π⟯ K r, ValuationSubring.mem_comap.1 r.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

instance (O : ValuationSubring K) (π : K) : Algebra (v746011 k O π) O := (w442223 k O π).toAlgebra

variable {O : ValuationSubring K} {π : K}

instance : IsLocalHom (algebraMap (v746011 k O π) O) := by
  refine ⟨fun r hr => ?_⟩
  obtain ⟨w, hw⟩ := hr.exists_left_inv
  have hK : (w : K) * algebraMap k⟮π⟯ K r = 1 := congrArg Subtype.val hw
  have hr0 : (r : k⟮π⟯) ≠ 0 := by
    rintro h
    rw [h, map_zero, mul_zero] at hK
    exact zero_ne_one hK
  have hinv : (r : k⟮π⟯)⁻¹ ∈ v746011 k O π := by
    rw [ValuationSubring.mem_comap, map_inv₀, ← eq_inv_of_mul_eq_one_left hK]
    exact w.2
  exact IsUnit.of_mul_eq_one (b := ⟨_, hinv⟩) (Subtype.ext (mul_inv_cancel₀ hr0))

theorem w145708 (hπ : v022011 K O π) : O.valuation π < 1 :=
  (hπ.2.2 π hπ.1).2 ⟨1, O.one_mem, (mul_one π).symm⟩

theorem v744574 (hπ : v022011 K O π) :
    (maximalIdeal (v746011 k O π)).map (algebraMap (v746011 k O π) O) = maximalIdeal O := by
  let w155602 : v746011 k O π := ⟨⟨π, mem_adjoin_simple_self k π⟩, ValuationSubring.mem_comap.2 hπ.1⟩
  have w960712 : w155602 ∈ maximalIdeal (v746011 k O π) := by
    intro hu
    have hm : algebraMap (v746011 k O π) O w155602 ∈ maximalIdeal O :=
      (ValuationSubring.valuation_lt_one_iff O _).2 (w145708 hπ)
    exact hm (hu.map _)
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun x hx => map_nonunit _ x hx) fun x hx => ?_
  rw [ValuationSubring.valuation_lt_one_iff] at hx
  obtain ⟨y, hy, hxy⟩ := (hπ.2.2 x x.2).1 hx
  have : x = algebraMap (v746011 k O π) O w155602 * ⟨y, hy⟩ := Subtype.ext hxy
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ w960712)

theorem w433640 [CharZero k] (hO : w358831 k K O) :
    CharZero (ResidueField (v746011 k O π)) := by
  let f : k →+* v746011 k O π := (algebraMap k k⟮π⟯).codRestrict (v746011 k O π) fun c => by
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
    exact hO c
  exact charZero_of_injective_ringHom ((residue _).comp f).injective

theorem w514900 (halg : Algebra.IsAlgebraic k⟮π⟯ K) (u : O) :
    IsAlgebraic (ResidueField (v746011 k O π)) (residue O u) := by
  obtain ⟨p, hp0, hpu⟩ := halg.isAlgebraic (u : K)
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => O.valuation (algebraMap k⟮π⟯ K (p.coeff j))) (nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := mem_support_iff.1 hi
  set q := p * C (p.coeff i)⁻¹ with hq
  have hqc : ∀ n, q.coeff n ∈ v746011 k O π := by
    intro n
    rw [ValuationSubring.mem_comap, hq, coeff_mul_C]
    apply ValuationSubring.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hn : n ∈ p.support
    · exact mul_inv_le_one_of_le₀ (hmax n hn) zero_le
    · rw [notMem_support_iff.1 hn]
      simp
  obtain ⟨q', hq'⟩ := (mem_lifts (f := (v746011 k O π).subtype) q).1 ((lifts_iff_coeff_lifts q).2 fun n => ⟨⟨_, hqc n⟩, rfl⟩)
  have w751579 : q'.coeff i = 1 := by
    apply Subtype.ext
    have h := congrArg (coeff · i) hq'
    simpa [coeff_map, hq, coeff_mul_C, hc] using h
  refine ⟨q'.map (residue _), fun h => ?_, ?_⟩
  · have h' := congrArg (coeff · i) h
    simp [coeff_map, w751579] at h'
  · have h1 : (algebraMap (ResidueField (v746011 k O π)) (ResidueField O)).comp (residue _) =
        (residue O).comp (algebraMap (v746011 k O π) O) := RingHom.ext fun x => by simp
    have h2 : O.subtype.comp (algebraMap (v746011 k O π) O) =
        (algebraMap k⟮π⟯ K).comp (v746011 k O π).subtype := RingHom.ext fun _ => rfl
    have h3 : q'.eval₂ (algebraMap (v746011 k O π) O) u = 0 := by
      apply Subtype.ext
      have h := Polynomial.hom_eval₂ q' (algebraMap (v746011 k O π) O) O.subtype u
      rw [h2, ← eval₂_map, hq'] at h
      rw [ZeroMemClass.coe_zero]
      refine h.trans ?_
      rw [← aeval_def]
      change aeval (u : K) q = 0
      rw [hq, aeval_mul, hpu, zero_mul]
    rw [aeval_def, eval₂_map, h1, ← Polynomial.hom_eval₂, h3, map_zero]

theorem w997893 [CharZero k] (hO : w358831 k K O) (halg : Algebra.IsAlgebraic k⟮π⟯ K) :
    Algebra.IsSeparable (ResidueField (v746011 k O π)) (ResidueField O) := by
  have := w433640 (π := π) hO
  have : Algebra.IsAlgebraic (ResidueField (v746011 k O π)) (ResidueField O) :=
    ⟨fun x => by
      obtain ⟨u, rfl⟩ := residue_surjective x
      exact w514900 halg u⟩
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

variable (k) in
abbrev v577469 (O : ValuationSubring K) (π : K) : Submodule O Ω[K⁄k] :=
  Submodule.span O {KaehlerDifferential.D k K π}

theorem w190717 {a : K} (ha : a ∈ O) {w : Ω[K⁄k]} (hw : w ∈ v577469 k O π) :
    a • w ∈ v577469 k O π := by
  have h := Submodule.smul_mem _ (⟨a, ha⟩ : O) hw
  rwa [← algebraMap_smul K] at h

theorem w817508 {w : Ω[K⁄k]} :
    w ∈ v577469 k O π ↔ ∃ a ∈ O, w = a • KaehlerDifferential.D k K π := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, (algebraMap_smul K a _).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, (algebraMap_smul K (⟨a, ha⟩ : O) _).symm⟩

theorem w351441 {a b : K} (ha : a ∈ O) (hb : b ∈ O)
    (w838079 : KaehlerDifferential.D k K a ∈ v577469 k O π)
    (w826361 : KaehlerDifferential.D k K b ∈ v577469 k O π) :
    KaehlerDifferential.D k K (a * b) ∈ v577469 k O π := by
  rw [Derivation.leibniz]
  exact add_mem (w190717 ha w826361) (w190717 hb w838079)

theorem w649022 {a : K} (ha : a⁻¹ ∈ O) (w838079 : KaehlerDifferential.D k K a ∈ v577469 k O π) :
    KaehlerDifferential.D k K a⁻¹ ∈ v577469 k O π := by
  rw [Derivation.leibniz_inv]
  exact w190717 (neg_mem (pow_mem ha 2)) w838079

theorem w713358 (hO : w358831 k K O) (w997113 : π ∈ O) (p : k[X]) : aeval π p ∈ O := by
  let A : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h := (aeval (⟨π, w997113⟩ : A) p).2
  rw [aeval_subalgebra_coe] at h
  exact h

theorem w130045 (hO : w358831 k K O) (w997113 : π ∈ O) (p : k[X]) :
    KaehlerDifferential.D k K (aeval π p) ∈ v577469 k O π := by
  rw [Derivation.map_aeval]
  exact w190717 (w713358 hO w997113 _) (Submodule.subset_span rfl)

theorem w418721 (hO : w358831 k K O) {c : k} (hc : c ≠ 0) :
    O.valuation (algebraMap k K c) = 1 := by
  have hu : IsUnit (⟨_, hO c⟩ : O) := IsUnit.of_mul_eq_one (b := ⟨_, hO c⁻¹⟩)
    (Subtype.ext (by simp [hc]))
  exact (O.valuation_eq_one_iff _).1 hu

theorem w233384 (hO : w358831 k K O) (hπ : v022011 K O π) {f : k[X]}
    (hf : f.coeff 0 ≠ 0) : O.valuation (aeval π f) = 1 := by
  obtain ⟨g, hg⟩ := X_dvd_sub_C (p := f)
  have hf' : aeval π f = algebraMap k K (f.coeff 0) + π * aeval π g := by
    have h := congrArg (aeval π) hg
    rw [map_sub, aeval_C, map_mul, aeval_X] at h
    rw [← h]
    ring
  have hc := w418721 hO hf
  rw [hf', Valuation.map_add_eq_of_lt_left, hc]
  rw [hc, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, w713358 hO hπ.1 g⟩))
    (w145708 hπ)

theorem w865917 (hO : w358831 k K O) (hπ : v022011 K O π) (r : k⟮π⟯)
    (hr : (r : K) ∈ O) : KaehlerDifferential.D k K (r : K) ∈ v577469 k O π := by
  obtain ⟨p, q, hpq⟩ := (mem_adjoin_simple_iff k (r : K)).1 r.2
  by_cases hp : p = 0
  · rw [hpq, hp, map_zero, zero_div, map_zero]
    exact zero_mem _
  by_cases hq : q = 0
  · rw [hpq, hq, map_zero, div_zero, map_zero]
    exact zero_mem _
  obtain ⟨p₀, hp₀, hpX⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  obtain ⟨q₀, hq₀, hqX⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq 0
  rw [map_zero, sub_zero] at hp₀ hpX hq₀ hqX
  have w940719 := w233384 hO hπ (fun h => hpX (X_dvd_iff.2 h))
  have w734758 := w233384 hO hπ (fun h => hqX (X_dvd_iff.2 h))
  have w307765 : aeval π q₀ ≠ 0 := fun h => by
    rw [h, map_zero] at w734758
    exact zero_ne_one w734758
  have w452736 : π ≠ 0 := hπ.2.1
  set b := p.rootMultiplicity 0
  set a := q.rootMultiplicity 0
  have hr' : (r : K) * (π ^ a * aeval π q₀) = π ^ b * aeval π p₀ := by
    rw [hpq, hp₀, hq₀, map_mul, map_mul, map_pow, map_pow, aeval_X]
    field_simp
  have hab : a ≤ b := by
    have w573381 := congrArg O.valuation hr'
    simp only [map_mul, map_pow, w940719, w734758, mul_one] at w573381
    have hle : O.valuation π ^ b ≤ O.valuation π ^ a := by
      rw [← w573381]
      exact mul_le_of_le_one_left' (O.valuation_le_one ⟨_, hr⟩)
    exact (pow_le_pow_iff_right_of_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w452736))
      (w145708 hπ)).1 hle
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hab
  have w240091 : (r : K) = aeval π (X ^ c * p₀) * (aeval π q₀)⁻¹ := by
    rw [hc, pow_add] at hr'
    have h1 : (r : K) * aeval π q₀ = π ^ c * aeval π p₀ :=
      mul_left_cancel₀ (pow_ne_zero a w452736) (by linear_combination hr')
    rw [map_mul, map_pow, aeval_X, eq_mul_inv_iff_mul_eq₀ w307765]
    exact h1
  rw [w240091]
  have hinv : (aeval π q₀)⁻¹ ∈ O := O.mem_of_valuation_le_one _ (by rw [map_inv₀, w734758, inv_one])
  exact w351441 (w713358 hO hπ.1 _) hinv (w130045 hO hπ.1 _)
    (w649022 hinv (w130045 hO hπ.1 _))

theorem w601936 [CharZero k] (hO : w358831 k K O) (w997113 : π ∈ O) (w647456 : Transcendental k π)
    [FiniteDimensional k⟮π⟯ K] (u : K) (hu : u ∈ O) :
    ∃ b ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K,
      ∃ c ∈ integralClosure (Algebra.adjoin k ({π} : Set K)) K, O.valuation c = 1 ∧ u * c = b := by
  have := w003775.w557687 w647456
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : IsDedekindDomain C := integralClosure.isDedekindDomain A k⟮π⟯ K
  have : IsFractionRing C K := IsIntegralClosure.isFractionRing_of_finite_extension A k⟮π⟯ K C
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c => (w003775.w809040 π c).2 c.2 O hO w997113
  let J : FractionalIdeal (nonZeroDivisors C) K := 1 ⊔ FractionalIdeal.spanSingleton _ u
  have w513829 : (J : Submodule C K) = 1 ⊔ Submodule.span C {u} := by
    simp [J, FractionalIdeal.coe_spanSingleton]
  have w562617 : (1 : K) ∈ J := by
    rw [← FractionalIdeal.mem_coe, w513829]
    exact Submodule.mem_sup_left (Submodule.mem_one.2 ⟨1, map_one _⟩)
  have w556180 : u ∈ J := by
    rw [← FractionalIdeal.mem_coe, w513829]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)
  have w632629 : J ≠ 0 := fun h => by
    rw [h, FractionalIdeal.mem_zero_iff] at w562617
    exact one_ne_zero w562617
  have w417243 : ∀ y ∈ J, y ∈ O := by
    intro y hy
    rw [← FractionalIdeal.mem_coe, w513829, Submodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
    obtain ⟨c₁, rfl⟩ := Submodule.mem_one.1 hy₁
    obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.1 hy₂
    refine add_mem (w731079 c₁) ?_
    rw [Algebra.smul_def]
    exact mul_mem (w731079 c₂) hu
  have key : ∃ x ∈ J⁻¹, ¬ O.valuation x < 1 := by
    by_contra! w264725
    have h1 : (1 : K) ∈ J * J⁻¹ := by
      rw [mul_inv_cancel₀ w632629]
      exact FractionalIdeal.one_mem_one _
    have : O.valuation (1 : K) < 1 := by
      refine FractionalIdeal.mul_induction_on h1 (fun i hi j hj => ?_) (fun x y hx hy => ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (O.valuation_le_one ⟨i, w417243 i hi⟩)) (w264725 j hj)
      · exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
    rw [map_one] at this
    exact lt_irrefl _ this
  obtain ⟨x, hx, hxv⟩ := key
  rw [FractionalIdeal.mem_inv_iff w632629] at hx
  obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (hx 1 w562617)
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).1 (hx u w556180)
  rw [mul_one] at hc
  refine ⟨b, b.2, c, c.2, ?_, ?_⟩
  · have hc' : (c : K) = x := hc
    rw [hc']
    exact le_antisymm (O.valuation_le_one ⟨x, hc' ▸ w731079 c⟩) (not_lt.1 hxv)
  · have hc' : (c : K) = x := hc
    have hb' : (b : K) = x * u := hb
    rw [hc', hb', mul_comm]

theorem w519501 [CharZero k] (hO : w358831 k K O) (w997113 : π ∈ O)
    (w647456 : Transcendental k π) [FiniteDimensional k⟮π⟯ K] : Algebra.EssFiniteType (v746011 k O π) O := by
  have := w003775.w557687 w647456
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set A := Algebra.adjoin k ({π} : Set K)
  set C := integralClosure A K
  have : Module.Finite A C := IsIntegralClosure.finite A k⟮π⟯ K C
  have w731079 : ∀ c : C, (c : K) ∈ O := fun c => (w003775.w809040 π c).2 c.2 O hO w997113
  obtain ⟨g, hg⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A C).FG)
  let tov129527 : C → O := fun c => ⟨c, w731079 c⟩
  classical
  have hmem : ∀ c : C, tov129527 c ∈ Algebra.adjoin (v746011 k O π) ((g.image tov129527 : Finset O) : Set O) := by
    intro c
    have hc : c ∈ Algebra.adjoin A (g : Set C) := hg ▸ Algebra.mem_top
    induction hc using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx))
    | algebraMap a =>
      let r : v746011 k O π := ⟨⟨(a : K), IntermediateField.algebra_adjoin_le_adjoin k _ a.2⟩,
        ValuationSubring.mem_comap.2 (w731079 (algebraMap A C a))⟩
      have : tov129527 (algebraMap A C a) = algebraMap (v746011 k O π) O r := rfl
      rw [this]
      exact Subalgebra.algebraMap_mem _ r
    | add x y _ _ hx hy =>
      have : tov129527 (x + y) = tov129527 x + tov129527 y := rfl
      rw [this]
      exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have : tov129527 (x * y) = tov129527 x * tov129527 y := rfl
      rw [this]
      exact mul_mem hx hy
  rw [Algebra.essFiniteType_iff]
  refine ⟨g.image tov129527, fun u => ?_⟩
  obtain ⟨b, hb, c, hc, hvc, hbc⟩ := w601936 hO w997113 w647456 u u.2
  refine ⟨tov129527 ⟨c, hc⟩, hmem _, (O.valuation_eq_one_iff _).2 hvc, ?_⟩
  have : u * tov129527 ⟨c, hc⟩ = tov129527 ⟨b, hb⟩ := Subtype.ext hbc
  rw [this]
  exact hmem _

end w477040

open w477040 in
theorem w520575 : w477040 := by
  intro k K _ _ _ _ t ht hfin O π hO hπ u hu
  have w647456 := w867230.w437477 hO hπ
  have w592256 := w867230.w718093 t ht hfin
  have halg := v248178 w592256 w647456
  have := v805912 ht hfin w647456
  obtain ⟨bas, w156263⟩ := w330185.v059528 w592256 π w647456
  have w372603 : KaehlerDifferential.D k K π ≠ 0 := w156263 ▸ bas.ne_zero ()
  have := w519501 hO hπ.1 w647456
  have := w997893 (π := π) hO halg
  have : Algebra.FormallyUnramified (v746011 k O π) O := .of_map_maximalIdeal (v744574 hπ)
  have w264725 : ∀ w : Ω[O⁄ℤ], KaehlerDifferential.map ℤ k O K w ∈ v577469 k O π := by
    intro w
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_mapBaseChange_map ℤ (v746011 k O π) O w).1
      (Subsingleton.elim _ _)
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [map_add, map_add]
      exact add_mem hx hy
    | tmul o w' =>
      rw [KaehlerDifferential.mapBaseChange_tmul, map_smul]
      refine Submodule.smul_mem _ o ?_
      have hw' : w' ∈ Submodule.span (v746011 k O π) (Set.range (KaehlerDifferential.D ℤ (v746011 k O π))) := by
        rw [KaehlerDifferential.span_range_derivation]
        trivial
      induction hw' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨r, rfl⟩ := hw
        rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D]
        exact w865917 hO hπ r.1 (ValuationSubring.mem_comap.1 r.2)
      | zero => simp
      | add x y _ _ hx hy =>
        rw [map_add, map_add]
        exact add_mem hx hy
      | smul r x _ hx =>
        rw [map_smul, ← algebraMap_smul O r, map_smul]
        exact Submodule.smul_mem _ _ hx
  obtain ⟨a, ha, w575570⟩ := w817508.1 (by simpa using w264725 (KaehlerDifferential.D ℤ O ⟨u, hu⟩))
  have hD := w867230.w355651 ⟨a, w575570⟩
  have h0 : (w189505 k K π u - a) • KaehlerDifferential.D k K π = 0 := by
    rw [sub_smul, ← hD, ← w575570, sub_self]
  rw [sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right w372603)]
  exact ha

end w439130.w843312
