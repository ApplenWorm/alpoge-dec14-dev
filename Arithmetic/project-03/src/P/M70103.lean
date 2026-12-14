module
public import Mathlib

@[expose] public section

noncomputable section

namespace w387988.w897473.w861345.v816798

open IsDedekindDomain WithZero

theorem w021187 (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) [FiniteDimensional (IntermediateField.adjoin k {t}) K] :
    ∃ δ : Derivation k K K, δ t = 1 ∧
      ∀ u, KaehlerDifferential.D k K u = δ u • KaehlerDifferential.D k K t := by
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let T : Unit → K := fun _ => t
  have hrange : Set.range T = {t} := Set.range_const
  have _ : Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have hS : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range T)) K := by
    rw [hrange]
    open IntermediateField.algebraAdjoinAdjoin in
    exact Algebra.IsAlgebraic.trans _ (IntermediateField.adjoin k {t}) _
  have hind : AlgebraicIndependent k T := algebraicIndependent_unique_type_iff.mpr ht
  let _ : Algebra (MvPolynomial Unit k) K :=
    (MvPolynomial.aeval T : MvPolynomial Unit k →ₐ[k] K).toRingHom.toAlgebra
  have w428092 : ∀ p, algebraMap (MvPolynomial Unit k) K p = MvPolynomial.aeval T p := fun _ => rfl
  have _ : IsScalarTower k (MvPolynomial Unit k) K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [w428092, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have _ : FaithfulSMul (MvPolynomial Unit k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hind
  have halg : ∀ x : K, IsAlgebraic (MvPolynomial Unit k) x := by
    intro x
    rw [Algebra.adjoin_range_eq_range_aeval] at hS
    obtain ⟨p, hp0, hpx⟩ := hS.isAlgebraic x
    have hsurj : Function.Surjective
        (MvPolynomial.aeval T : MvPolynomial Unit k →ₐ[k] K).rangeRestrict :=
      AlgHom.rangeRestrict_surjective _
    obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1
      ((Polynomial.lifts_iff_coeff_lifts p).2 fun n => hsurj (p.coeff n))
    refine ⟨q, fun h => hp0 (by rw [← hq, h, Polynomial.map_zero]), ?_⟩
    have hcomp : (algebraMap (MvPolynomial.aeval T : MvPolynomial Unit k →ₐ[k] K).range K).comp
        ((MvPolynomial.aeval T : MvPolynomial Unit k →ₐ[k] K).rangeRestrict :
          MvPolynomial Unit k →+* _) = algebraMap (MvPolynomial Unit k) K := rfl
    rw [Polynomial.aeval_def, ← hcomp, ← Polynomial.eval₂_map]
    erw [hq]
    rw [← Polynomial.aeval_def, hpx]
  have _ : Algebra.IsAlgebraic (MvPolynomial Unit k) K := ⟨halg⟩
  let _ : Algebra (FractionRing (MvPolynomial Unit k)) K :=
    FractionRing.liftAlgebra (MvPolynomial Unit k) K
  have _ : IsScalarTower (MvPolynomial Unit k) (FractionRing (MvPolynomial Unit k)) K :=
    FractionRing.isScalarTower_liftAlgebra (MvPolynomial Unit k) K
  have _ : CharZero (FractionRing (MvPolynomial Unit k)) :=
    (algebraMap (FractionRing (MvPolynomial Unit k)) K).charZero
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial Unit k)) K :=
    Algebra.IsAlgebraic.extendScalars
      (IsFractionRing.injective (MvPolynomial Unit k) (FractionRing (MvPolynomial Unit k)))
  have _ : Algebra.FormallyEtale (MvPolynomial Unit k) (FractionRing (MvPolynomial Unit k)) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors (MvPolynomial Unit k))
  have _ : Algebra.FormallyEtale (FractionRing (MvPolynomial Unit k)) K :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have _ : Algebra.FormallyEtale (MvPolynomial Unit k) K :=
    Algebra.FormallyEtale.comp (MvPolynomial Unit k) (FractionRing (MvPolynomial Unit k)) K
  have hb := KaehlerDifferential.isBaseChange_of_formallyEtale k (MvPolynomial Unit k) K
  let b := hb.basis (KaehlerDifferential.mvPolynomialBasis k Unit)
  have w108647 : b () = KaehlerDifferential.D k K t := by
    rw [IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D, w428092, MvPolynomial.aeval_X]
  refine ⟨(b.coord ()).compDer (KaehlerDifferential.D k K), ?_, fun u => ?_⟩
  · change b.coord () (KaehlerDifferential.D k K t) = 1
    rw [← w108647, b.coord_apply, b.repr_self, Finsupp.single_eq_same]
  · change _ = b.coord () (KaehlerDifferential.D k K u) • _
    conv_lhs => rw [← b.sum_repr (KaehlerDifferential.D k K u)]
    rw [Fintype.sum_unique, w108647, b.coord_apply]

section w687158

variable {B : Type*} [CommRing B] [IsDedekindDomain B]

theorem w382605 (P : HeightOneSpectrum B) {b : B} (hb : b ≠ 0) :
    ∃ m : ℕ, P.intValuation b = exp (-(m : ℤ)) :=
  ⟨_, P.intValuation_eq_exp_neg_multiplicity hb⟩

theorem w711263 (P : HeightOneSpectrum B) {b : B} {m : ℕ}
    (hm : P.intValuation b = exp (-(m : ℤ))) :
    ∃ Q : Ideal B, Ideal.span {b} = P.asIdeal ^ m * Q ∧ ¬ Q ≤ P.asIdeal := by
  have hb : b ∈ P.asIdeal ^ m := (P.intValuation_le_pow_iff_mem b m).1 hm.le
  obtain ⟨Q, hQ⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 hb)
  refine ⟨Q, hQ, fun hQP => ?_⟩
  have h1 : b ∈ P.asIdeal ^ (m + 1) := by
    have h1 : b ∈ Ideal.span {b} := Ideal.mem_span_singleton_self b
    rw [hQ] at h1
    rw [pow_succ]
    exact Ideal.mul_mono_right hQP h1
  have h2 := (P.intValuation_le_pow_iff_mem b (m + 1)).2 h1
  rw [hm, exp_le_exp] at h2
  push_cast at h2
  omega

theorem w184672 {A : Type*} [CommRing A] [Algebra A B] (P : HeightOneSpectrum B)
    {α : A} {e : ℕ} (hα : Ideal.span {α} = P.asIdeal.comap (algebraMap A B))
    (he : P.intValuation (algebraMap A B α) = exp (-(e : ℤ))) : 0 < e := by
  have h1 : algebraMap A B α ∈ P.asIdeal := by
    have : α ∈ P.asIdeal.comap (algebraMap A B) := hα ▸ Ideal.mem_span_singleton_self α
    exact this
  have := (P.intValuation_lt_one_iff_mem _).2 h1
  rw [he, ← exp_zero, exp_lt_exp] at this
  omega

variable {L : Type*} [Field L] [Algebra B L] [IsFractionRing B L]

theorem w637877 (P : HeightOneSpectrum B) {b : B} (hb : b ∉ P.asIdeal) :
    P.valuation L (algebraMap B L b) = 1 := by
  rw [P.valuation_of_algebraMap]
  exact le_antisymm (P.intValuation_le_one b)
    (not_lt.1 fun h => hb ((P.intValuation_lt_one_iff_mem b).1 h))

theorem w290022 (P : HeightOneSpectrum B) {c : L}
    (hc : P.valuation L c ≤ 1) :
    ∃ y : B, y ∉ P.asIdeal ∧ ∃ z : B, algebraMap B L y * c = algebraMap B L z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) c
  have w055743 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap B L b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨m, hm⟩ := w382605 P w055743
  obtain ⟨Q, hQ, hQP⟩ := w711263 P hm
  obtain ⟨y, w879846, w883883⟩ := Set.not_subset.1 hQP
  have hvb : 0 < P.valuation L (algebraMap B L b) := by
    rw [P.valuation_of_algebraMap, hm]; exact exp_pos
  have ha : a ∈ P.asIdeal ^ m := by
    rw [← P.intValuation_le_pow_iff_mem, ← hm, ← P.valuation_of_algebraMap (K := L),
      ← P.valuation_of_algebraMap (K := L)]
    rw [map_div₀] at hc
    exact (div_le_one₀ hvb).1 hc
  have hmem : a * y ∈ Ideal.span {b} := hQ ▸ Ideal.mul_mem_mul ha w879846
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
  refine ⟨y, w883883, z, ?_⟩
  have hz' := congrArg (algebraMap B L) hz
  simp only [map_mul] at hz'
  field_simp
  linear_combination hz'.symm

theorem w793345 (O : ValuationSubring L) (hB : ∀ b : B, algebraMap B L b ∈ O) :
    (∀ c : L, c ∈ O) ∨ ∃ P : HeightOneSpectrum B, ∀ c : L, P.valuation L c ≤ 1 → c ∈ O := by
  have hle : ∀ b : B, O.valuation (algebraMap B L b) ≤ 1 := fun b =>
    (O.valuation_le_one_iff _).2 (hB b)
  let I : Ideal B :=
    { carrier := {b | O.valuation (algebraMap B L b) < 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
        exact lt_of_le_of_lt (O.valuation.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c b hb => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at hb ⊢
        exact (mul_le_of_le_one_left' (hle c)).trans_lt hb }
  have w703215 : ∀ b, b ∈ I ↔ O.valuation (algebraMap B L b) < 1 := fun _ => Iff.rfl
  have hinv : ∀ b, b ∉ I → (algebraMap B L b)⁻¹ ∈ O := fun b hb => by
    rw [w703215, not_lt] at hb
    rw [← O.valuation_le_one_iff, map_inv₀, le_antisymm (hle b) hb, inv_one]
  by_cases hI : I = ⊥
  · left
    intro c
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := B) c
    have w577920 : b ∉ I := by
      rw [hI]; exact fun h => nonZeroDivisors.ne_zero hb ((Submodule.mem_bot B).1 h)
    rw [div_eq_mul_inv]
    exact mul_mem (hB a) (hinv b w577920)
  · right
    have hprime : I.IsPrime := by
      refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
      · have h1 : (1 : B) ∈ I := h ▸ Submodule.mem_top
        rw [w703215, map_one, map_one] at h1
        exact lt_irrefl _ h1
      · rw [w703215, map_mul, map_mul] at hxy
        by_contra w713276
        push Not at w713276
        rw [w703215, w703215, not_lt, not_lt] at w713276
        rw [le_antisymm (hle x) w713276.1, le_antisymm (hle y) w713276.2, mul_one] at hxy
        exact lt_irrefl _ hxy
    refine ⟨⟨I, hprime, hI⟩, fun c hc => ?_⟩
    obtain ⟨y, hy, z, hz⟩ := w290022 ⟨I, hprime, hI⟩ hc
    have hy0 : algebraMap B L y ≠ 0 := fun h0 => hy (by
      rw [(IsFractionRing.injective B L).eq_iff.1 (h0.trans (map_zero _).symm)]; exact I.zero_mem)
    have : c = algebraMap B L z * (algebraMap B L y)⁻¹ := by
      rw [← hz]; field_simp
    rw [this]
    exact mul_mem (hB z) (hinv y hy)

end w687158

section Different

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A F L B : Type*} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
  [IsFractionRing A F] [Field L] [Algebra F L] [Algebra A L] [IsScalarTower A F L]
  [Algebra.IsSeparable F L] [CommRing B] [Algebra B L]
  [Algebra A B] [IsScalarTower A B L] [IsIntegralClosure B A L] [IsDedekindDomain B]
  [IsFractionRing B L] [Module.Finite A B] [Module.IsTorsionFree A B]

omit [IsIntegralClosure B A L] in
include F L in
private theorem w747672 :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  have H : RingHom.comp (algebraMap (FractionRing A) (FractionRing B))
      ↑(FractionRing.algEquiv A F).symm.toRingEquiv =
        RingHom.comp ↑(FractionRing.algEquiv B L).symm.toRingEquiv (algebraMap F L) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext
    simp only [RingHom.coe_comp, RingHom.coe_coe,
      AlgEquiv.coe_ringEquiv, Function.comp_apply, AlgEquiv.commutes,
      ← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply A B L, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
  exact Algebra.IsSeparable.of_equiv_equiv _ _ H

include F L in
theorem w305327 (P : HeightOneSpectrum B) {α : A} {e : ℕ}
    (hα : Ideal.span {α} = P.asIdeal.comap (algebraMap A B))
    (he : P.intValuation (algebraMap A B α) = exp (-(e : ℤ))) :
    differentIdeal A B ≤ P.asIdeal ^ (e - 1) := by
  have := w747672 (A := A) (F := F) (L := L) (B := B)
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  have : (P.asIdeal.comap (algebraMap A B)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A B)
      (Algebra.IsIntegral.isIntegral) P.asIdeal
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at he
    exact exp_ne_zero he.symm
  have hp : P.asIdeal.comap (algebraMap A B) ≠ ⊥ := by
    rw [← hα]; simpa using hα0
  have hmem : algebraMap A B α ∈ P.asIdeal ^ e := (P.intValuation_le_pow_iff_mem _ e).1 he.le
  have hdvd : P.asIdeal ^ e ∣ (P.asIdeal.comap (algebraMap A B)).map (algebraMap A B) := by
    rw [← hα, Ideal.map_span, Set.image_singleton, Ideal.dvd_iff_le,
      Ideal.span_singleton_le_iff_mem]
    exact hmem
  exact Ideal.dvd_iff_le.1 (pow_sub_one_dvd_differentIdeal A P.asIdeal e hp hdvd)

include F L in
theorem w888562 (P : HeightOneSpectrum B) {α : A} {e : ℕ}
    (hα : Ideal.span {α} = P.asIdeal.comap (algebraMap A B))
    (he : P.intValuation (algebraMap A B α) = exp (-(e : ℤ)))
    [CharZero (A ⧸ P.asIdeal.comap (algebraMap A B))] :
    ¬ differentIdeal A B ≤ P.asIdeal ^ e := by
  have := w747672 (A := A) (F := F) (L := L) (B := B)
  have : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  set p := P.asIdeal.comap (algebraMap A B) with w218842
  have : p.IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A B)
      (Algebra.IsIntegral.isIntegral) P.asIdeal
  obtain ⟨Q, hQ, hQP⟩ := w711263 P he
  have hPQ : P.asIdeal ^ e * Q = p.map (algebraMap A B) := by
    rw [← hα, Ideal.map_span, Set.image_singleton, hQ]
  have he0 : e ≠ 0 := (w184672 P hα he).ne'
  have hsup : P.asIdeal ⊔ Q = ⊤ := by
    by_contra h
    exact hQP (le_sup_right.trans (P.isMaximal.eq_of_le h le_sup_left).ge)
  have hcop : IsCoprime (P.asIdeal ^ e) Q :=
    (Ideal.isCoprime_iff_sup_eq.2 hsup).pow_left
  obtain ⟨i, hi, x, hx, hix⟩ := Ideal.isCoprime_iff_exists.1 hcop
  let _ : Field (A ⧸ p) := Ideal.Quotient.field p
  rw [← Ideal.dvd_iff_le]
  refine not_dvd_differentIdeal_of_intTrace_not_mem A (P.asIdeal ^ e) Q hPQ x hx ?_
  let _ : Algebra (A ⧸ p) (B ⧸ Q) := Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hPQ]; exact Ideal.mul_le_inf.trans inf_le_right)
  let _ : Algebra (A ⧸ p) (B ⧸ P.asIdeal ^ e) := Ideal.Quotient.algebraQuotientOfLEComap (by
      rw [← Ideal.map_le_iff_le_comap, ← hPQ]; exact Ideal.mul_le_inf.trans inf_le_left)
  have : IsScalarTower A (A ⧸ p) (B ⧸ Q) := .of_algebraMap_eq' rfl
  have : IsScalarTower A (A ⧸ p) (B ⧸ P.asIdeal ^ e) := .of_algebraMap_eq' rfl
  have : Module.Finite (A ⧸ p) (B ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ Q)
  have : Module.Finite (A ⧸ p) (B ⧸ P.asIdeal ^ e) :=
    Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P.asIdeal ^ e)
  have w713276 : P.asIdeal ^ e ≠ ⊤ := fun h =>
    P.isMaximal.ne_top (eq_top_iff.2 (h.ge.trans (Ideal.pow_le_self he0)))
  have : Nontrivial (B ⧸ P.asIdeal ^ e) := Ideal.Quotient.nontrivial_iff.2 w713276
  let eqv : (B ⧸ p.map (algebraMap A B)) ≃ₐ[A ⧸ p] ((B ⧸ P.asIdeal ^ e) × B ⧸ Q) :=
    { __ := (Ideal.quotEquivOfEq hPQ.symm).trans
        (Ideal.quotientMulEquivQuotientProd (P.asIdeal ^ e) Q hcop),
      commutes' := Quotient.ind fun _ ↦ rfl }
  have h1 : (eqv (Ideal.Quotient.mk _ x)).1 = 1 := by
    change Ideal.Quotient.mk (P.asIdeal ^ e) x = 1
    rw [← map_one (Ideal.Quotient.mk (P.asIdeal ^ e)), Ideal.Quotient.eq, ← hix]
    simpa using hi
  have h2 : (eqv (Ideal.Quotient.mk _ x)).2 = 0 := by
    change Ideal.Quotient.mk Q x = 0
    rwa [Ideal.Quotient.eq_zero_iff_mem]
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Algebra.trace_quotient_eq_of_isDedekindDomain,
    ← Algebra.trace_eq_of_algEquiv eqv, Algebra.trace_prod_apply, h1, h2, map_zero, add_zero,
    ← map_one (algebraMap (A ⧸ p) (B ⧸ P.asIdeal ^ e)), Algebra.trace_algebraMap, nsmul_eq_mul,
    mul_one]
  exact Nat.cast_ne_zero.2 Module.finrank_pos.ne'

omit [Algebra.IsSeparable F L] [IsFractionRing B L] [Module.Finite A B]
  [Module.IsTorsionFree A B] in
include F L in
theorem v049468 [IsPrincipalIdealRing A] (P : HeightOneSpectrum B) :
    ∃ (α : A) (e : ℕ), Ideal.span {α} = P.asIdeal.comap (algebraMap A B) ∧
      P.intValuation (algebraMap A B α) = exp (-(e : ℤ)) := by
  set α := Submodule.IsPrincipal.generator (P.asIdeal.comap (algebraMap A B))
  have hα : Ideal.span {α} = P.asIdeal.comap (algebraMap A B) :=
    Submodule.IsPrincipal.span_singleton_generator _
  obtain ⟨b, w523364, w055743⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.ne_bot
  have w713276 : P.asIdeal.comap (algebraMap A B) ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem w055743 w523364 (IsIntegralClosure.isIntegral A L b)
  have hα0 : algebraMap A B α ≠ 0 := by
    intro h
    apply w713276
    rw [← hα, Ideal.span_singleton_eq_bot]
    have h' : algebraMap A L α = 0 := by
      rw [IsScalarTower.algebraMap_apply A B L, h, map_zero]
    rw [IsScalarTower.algebraMap_apply A F L] at h'
    exact (IsFractionRing.injective A F) ((algebraMap F L).injective (h'.trans (map_zero _).symm)
      |>.trans (map_zero _).symm)
  obtain ⟨e, he⟩ := w382605 P hα0
  exact ⟨α, e, hα, he⟩

include F in
theorem w826788 [FiniteDimensional F L] [IsPrincipalIdealRing A]
    (hchar : ∀ P : HeightOneSpectrum B, CharZero (A ⧸ P.asIdeal.comap (algebraMap A B)))
    {s : L} :
    s ∈ FractionalIdeal.dual A F (1 : FractionalIdeal (nonZeroDivisors B) L) ↔
      ∀ (P : HeightOneSpectrum B) (α : A) (e : ℕ),
        Ideal.span {α} = P.asIdeal.comap (algebraMap A B) →
        P.intValuation (algebraMap A B α) = exp (-(e : ℤ)) →
          P.valuation L s ≤ exp ((e : ℤ) - 1) := by
  have := w747672 (A := A) (F := F) (L := L) (B := B)
  have hD := coeIdeal_differentIdeal A F L B
  have hD0 : ((differentIdeal A B : Ideal B) : FractionalIdeal (nonZeroDivisors B) L) ≠ 0 := by
    rw [hD]; exact inv_ne_zero (FractionalIdeal.dual_ne_zero A F one_ne_zero)
  rw [← inv_inv (FractionalIdeal.dual A F _), ← hD, FractionalIdeal.mem_inv_iff hD0]
  constructor
  · intro h P α e hα he
    have w185820 := hchar P
    obtain ⟨y, w492350, w883883⟩ :=
      Set.not_subset.1 (w888562 (F := F) (L := L) P hα he)
    have hy0 : y ≠ 0 := fun h0 => w883883 (h0 ▸ Ideal.zero_mem _)
    obtain ⟨j, hj⟩ := w382605 P hy0
    have w862095 : j < e := by
      by_contra w862095
      apply w883883
      rw [SetLike.mem_coe, ← P.intValuation_le_pow_iff_mem, hj, exp_le_exp]
      omega
    obtain ⟨b, hb⟩ := FractionalIdeal.mem_one_iff _ |>.1
      (h _ ((FractionalIdeal.mem_coeIdeal _).2 ⟨y, w492350, rfl⟩))
    have hyL : algebraMap B L y ≠ 0 := by
      rw [Ne, ← map_zero (algebraMap B L)]; exact (IsFractionRing.injective B L).ne hy0
    have hvs : P.valuation L s = P.valuation L (s * algebraMap B L y) *
        (P.valuation L (algebraMap B L y))⁻¹ := by
      rw [map_mul, mul_inv_cancel_right₀]
      exact (map_ne_zero _).2 hyL
    rw [hvs, ← hb, P.valuation_of_algebraMap, P.valuation_of_algebraMap, hj, ← exp_neg, neg_neg]
    calc P.intValuation b * exp (j : ℤ) ≤ 1 * exp (j : ℤ) :=
          mul_le_mul' (P.intValuation_le_one b) le_rfl
      _ = exp (j : ℤ) := one_mul _
      _ ≤ exp ((e : ℤ) - 1) := by rw [exp_le_exp]; omega
  · intro h y hy
    obtain ⟨y, w492350, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hy
    rw [FractionalIdeal.mem_one_iff]
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro P
    obtain ⟨α, e, hα, he⟩ := v049468 (A := A) (F := F) (L := L) P
    have he0 := w184672 P hα he
    have hy : y ∈ P.asIdeal ^ (e - 1) := w305327 (F := F) (L := L) P hα he w492350
    have hyv := (P.intValuation_le_pow_iff_mem y (e - 1)).2 hy
    rw [map_mul, P.valuation_of_algebraMap]
    calc P.valuation L s * P.intValuation y ≤ exp ((e : ℤ) - 1) * exp (-((e - 1 : ℕ) : ℤ)) :=
          mul_le_mul' (h P α e hα he) hyv
      _ = 1 := by rw [← exp_add, ← exp_zero]; congr 1; omega

end Different

end w387988.w897473.w861345.v816798
