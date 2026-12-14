module
public import P.M18382

public section

noncomputable section

namespace w439130.w611278

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem w265713 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h


private theorem v373765.v028001 {F' : Type} [Field F']
    {A W : ValuationSubring F'} [IsDiscreteValuationRing A] (h : A ≤ W) (hW : W ≠ ⊤) :
    W = A := by
  by_contra w713276
  obtain ⟨x, hxW, hxA⟩ := SetLike.exists_of_lt (lt_of_le_of_ne h (Ne.symm w713276))
  apply hW
  rw [eq_top_iff]
  intro y _
  by_cases hyA : y ∈ A
  · exact h hyA
  have hx0 : x ≠ 0 := fun e => hxA (e ▸ A.zero_mem)
  have hy0 : y ≠ 0 := fun e => hyA (e ▸ A.zero_mem)
  have ha : x⁻¹ ∈ A := (A.mem_or_inv_mem x).resolve_left hxA
  have hb : y⁻¹ ∈ A := (A.mem_or_inv_mem y).resolve_left hyA
  have hamax : (⟨x⁻¹, ha⟩ : A) ∈ IsLocalRing.maximalIdeal A := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨v, w573381⟩ := isUnit_iff_exists_inv.1 hu
    apply hxA
    have hv' : x⁻¹ * (v : F') = 1 := congrArg Subtype.val w573381
    have : x = v := by
      field_simp at hv'
      exact hv'.symm
    rw [this]
    exact v.2
  have w055743 : (⟨y⁻¹, hb⟩ : A) ≠ 0 := fun e => inv_ne_zero hy0 (congrArg Subtype.val e)
  have w062432 : (⟨x⁻¹, ha⟩ : A) ∈ (Ideal.span {(⟨y⁻¹, hb⟩ : A)}).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hPb, hP⟩
    have hP0 : P ≠ ⊥ := fun e => w055743 (by
      have := hPb (Ideal.mem_span_singleton_self _)
      rwa [e, Ideal.mem_bot] at this)
    rw [IsLocalRing.eq_maximalIdeal (hP.isMaximal hP0)]
    exact hamax
  obtain ⟨n, hn⟩ := w062432
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
  have hc' : (c : F') * y⁻¹ = x⁻¹ ^ n := congrArg Subtype.val hc
  have hy : y = c * x ^ n := by
    rw [inv_pow] at hc'
    field_simp at hc'
    linear_combination (exp := 1) -hc'
  rw [hy]
  exact W.mul_mem _ _ (h c.2) (W.pow_mem hxW n)


private theorem w592693 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : O.valuation x < 1) : x⁻¹ ∉ O := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le]
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).2 h

open Polynomial IntermediateField in
private theorem w962924 (F M : IntermediateField L' K)
    (O : ValuationSubring K) (w630093 : F ≤ M) [FiniteDimensional F (extendScalars w630093)]
    (z : extendScalars w630093) (hI : ∀ i, ((minpoly F z).coeff i : K) ∈ O) (hz : (z : K) ∈ O) :
    ((Algebra.norm F z : F) : K) ∈ O ∧
      ((z : K)⁻¹ ∉ O → ((Algebra.norm F z : F) : K)⁻¹ ∉ O) := by
  have hint : IsIntegral F z := .of_finite F z
  set g := minpoly F z with w799495
  have hN : Algebra.norm F z = ((-1) ^ g.natDegree * g.coeff 0) ^
      Module.finrank F⟮z⟯ (extendScalars w630093) := by
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen,
      minpoly_gen, adjoin.powerBasis_dim]
  set k := Module.finrank F⟮z⟯ (extendScalars w630093) with w082246
  have hcoe : ((Algebra.norm F z : F) : K) = ((-1) ^ g.natDegree * (g.coeff 0 : K)) ^ k := by
    rw [hN]
    push_cast
    rfl
  have hm1 : (-1 : K) ^ g.natDegree ∈ O := pow_mem (neg_mem (one_mem O)) _
  refine ⟨?_, fun hz' => ?_⟩
  · rw [hcoe]
    exact pow_mem (O.mul_mem _ _ hm1 (hI 0)) k
  have w333658 : (z : K) ≠ 0 := fun h => hz' (by rw [h, inv_zero]; exact O.zero_mem)
  have w483633 := w265713 O w333658 hz'
  have hg : aeval (z : K) g = 0 := by
    have h2 := congrArg (IntermediateField.val (extendScalars w630093)) (minpoly.aeval F z)
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at h2
  have hq : aeval (z : K) g.divX ∈ O := by
    rw [aeval_eq_sum_range]
    refine sum_mem fun i _ => ?_
    rw [Algebra.smul_def]
    exact O.mul_mem _ _ (by rw [coeff_divX]; exact hI (i + 1)) (pow_mem hz i)
  have hg0 : (g.coeff 0 : K) = -(aeval (z : K) g.divX * z) := by
    have h3 := congrArg (aeval (z : K)) (divX_mul_X_add g)
    rw [map_add, map_mul, aeval_X, aeval_C, hg] at h3
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact h3
  have w961853 : O.valuation (g.coeff 0 : K) < 1 := by
    rw [hg0, Valuation.map_neg, map_mul]
    calc _ ≤ 1 * O.valuation (z : K) := mul_le_mul' ((O.valuation_le_one_iff _).2 hq) le_rfl
      _ < 1 := by rwa [one_mul]
  have hk : k ≠ 0 := Module.finrank_pos.ne'
  have w353545 : z ≠ 0 := fun h => w333658 (by rw [h]; rfl)
  have : Module.Free F (extendScalars w630093) := Module.Free.of_divisionRing _ _
  have w595136 : ((Algebra.norm F z : F) : K) ≠ 0 := fun h =>
    (Algebra.norm_ne_zero_iff.2 w353545) (Subtype.val_injective (h.trans rfl))
  refine w592693 O w595136 ?_
  rw [hcoe, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul]
  exact pow_lt_one₀ zero_le w961853 hk


open IntermediateField in
private theorem w691509 (hU : w254701)
    (F M : IntermediateField L' K) (O : ValuationSubring K) (w630093 : F ≤ M)
    [IsDiscreteValuationRing (O.comap (algebraMap F K))]
    (w476806 : HenselianLocalRing (O.comap (algebraMap F K)))
    [FiniteDimensional F (extendScalars w630093)] (z : extendScalars w630093) (hz : (z : K) ∈ O)
    (i : ℕ) :
    ((minpoly F z).coeff i : K) ∈ O := by
  set A := O.comap (algebraMap F K) with w948971
  let : Algebra A (extendScalars w630093) :=
    ((algebraMap F (extendScalars w630093)).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F (extendScalars w630093) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set W₁ := O.comap (algebraMap (extendScalars w630093) K) with hW₁
  have w011105 : W₁.comap (algebraMap F (extendScalars w630093)) = A := by
    ext x
    rfl
  have hzi : IsIntegral A z := by
    by_contra hni
    have w140992 : IsIntegrallyClosedIn (integralClosure A (extendScalars w630093)).toSubring
        (extendScalars w630093) :=
      inferInstanceAs (IsIntegrallyClosedIn (integralClosure A (extendScalars w630093)) _)
    obtain ⟨V, w410659, hzV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
      (R := (integralClosure A (extendScalars w630093)).toSubring) (x := z) hni
    have w030833 : A ≤ V.comap (algebraMap F (extendScalars w630093)) := fun a ha =>
      w410659 (isIntegral_algebraMap (x := (⟨a, ha⟩ : A)))
    have w209202 : V.comap (algebraMap F (extendScalars w630093)) ≠ ⊤ := by
      intro htop
      apply hzV
      have w737560 : ∀ x : F, algebraMap F (extendScalars w630093) x ∈ V := fun x => by
        have : x ∈ V.comap (algebraMap F (extendScalars w630093)) := htop ▸ trivial
        exact this
      let φ : F →+* V := (algebraMap F (extendScalars w630093)).codRestrict V.toSubring w737560
      have hint : IsIntegral F z := .of_finite F z
      have w450776 : IsIntegral V z := by
        refine ⟨(minpoly F z).map φ, (minpoly.monic hint).map φ, ?_⟩
        rw [Polynomial.eval₂_map]
        exact minpoly.aeval F z
      obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V)
        (K := extendScalars w630093)).1 w450776
      rw [← hy]
      exact y.2
    have w320070 := v373765.v028001 w030833 w209202
    have halg : Algebra.IsAlgebraic F (extendScalars w630093) := Algebra.IsAlgebraic.of_finite _ _
    have w891593 : HenselianLocalRing (W₁.comap (algebraMap F (extendScalars w630093))) := by
      rw [w011105]
      exact w476806
    have hWV := hU F (extendScalars w630093) halg W₁ V w891593 (w011105.trans w320070.symm)
    apply hzV
    rw [← hWV]
    exact hz
  have w159613 := minpoly.isIntegrallyClosed_eq_field_fractions' F hzi
  rw [w159613, Polynomial.coeff_map]
  exact ((minpoly A z).coeff i).2


theorem w578998 : w813422 := by
  unfold w813422 w594727
  intro hU L' K _ _ _ F M O w630093 w257657 w476806 hfd z
  have hI : ∀ w : IntermediateField.extendScalars w630093, (w : K) ∈ O →
      ∀ i, ((minpoly F w).coeff i : K) ∈ O := fun w hw i =>
    w691509 hU F M O w630093 w476806 w hw i
  constructor
  · intro hz
    exact (w962924 F M O w630093 z (hI z hz) hz).1
  · intro hN
    by_contra hz
    have w333658 : z ≠ 0 := fun e => hz (by rw [e]; exact O.zero_mem)
    have hw : ((z⁻¹ : IntermediateField.extendScalars w630093) : K) ∈ O := by
      rw [IntermediateField.coe_inv]
      exact (O.mem_or_inv_mem _).resolve_left hz
    have hw' : ((z⁻¹ : IntermediateField.extendScalars w630093) : K)⁻¹ ∉ O := by
      rw [IntermediateField.coe_inv, inv_inv]
      exact hz
    have h2 := (w962924 F M O w630093 z⁻¹ (hI _ hw) hw).2 hw'
    apply h2
    have w141814 : Algebra.norm F z⁻¹ = (Algebra.norm F z)⁻¹ := by
      have : Algebra.norm F z⁻¹ * Algebra.norm F z = 1 := by
        rw [← map_mul, inv_mul_cancel₀ w333658, map_one]
      exact eq_inv_of_mul_eq_one_left this
    rw [w141814, IntermediateField.coe_inv, inv_inv]
    exact hN


end w439130.w611278
