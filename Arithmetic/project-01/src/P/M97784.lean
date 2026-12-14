module
public import P.M32201
public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.RamificationInertia.Valuation

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w247410
open Polynomial NumberField IsDedekindDomain

section w647378
variable {L K Ω : Type} [Field L] [Field K] [Algebra L K] [Field Ω] [Algebra K Ω] [Algebra L Ω]
  [IsScalarTower L K Ω]

private theorem w372673 (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K))
    {α : Ω} (hα : IsIntegral L α) : (minpoly L α).natDegree ≤ (minpoly K α).natDegree := by
  have w500163 : IsIntegral K α := hα.tower_top
  have hl := integralClosure.mem_lifts_of_monic_of_dvd_map K (minpoly.monic hα)
    (minpoly.monic w500163) (minpoly.dvd_map_of_isScalarTower L K α)
  have hl' : minpoly K α ∈ lifts (algebraMap L K) := by
    rw [lifts_iff_coeff_lifts] at hl ⊢
    intro n
    obtain ⟨c, hc⟩ := hl n
    refine hK _ ?_
    rw [← hc]
    exact c.2.isAlgebraic
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hl'
  have w190203 : q ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hq
    exact minpoly.ne_zero w500163 hq.symm
  have w835976 : aeval α q = 0 := by
    rw [← aeval_map_algebraMap K, hq, minpoly.aeval]
  calc (minpoly L α).natDegree ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd L α w835976) w190203
    _ = (minpoly K α).natDegree := by
      rw [← hq, natDegree_map_eq_of_injective (algebraMap L K).injective]

private theorem w707704 [CharZero L]
    (hK : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) (E : IntermediateField L Ω)
    [FiniteDimensional L E] : E.LinearDisjoint K := by
  let pb := Field.powerBasisOfFiniteOfSeparable L E
  refine IntermediateField.LinearDisjoint.of_basis_left pb.basis ?_
  have hint : IsIntegral L ((pb.gen : E) : Ω) := (IsIntegral.of_finite L pb.gen).map E.val
  have hle : pb.dim ≤ (minpoly K ((pb.gen : E) : Ω)).natDegree := by
    rw [← pb.natDegree_minpoly, IntermediateField.minpoly_eq]
    exact w372673 hK hint
  convert (linearIndependent_pow (K := K) ((pb.gen : E) : Ω)).comp (Fin.castLE hle)
    (Fin.castLE_injective hle) using 1
  funext i
  simp [pb.basis_eq_pow]

private theorem w349924 (E : IntermediateField L Ω) [FiniteDimensional L E] {x : Ω}
    (hx : x ∈ IntermediateField.adjoin E (Set.range (algebraMap K Ω))) :
    ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K), x = ∑ i, (e i : Ω) * algebraMap K Ω (y i) := by
  have halg : ∀ z ∈ (E : Set Ω), IsAlgebraic K z := fun z hz =>
    (((IsIntegral.of_finite L (⟨z, hz⟩ : E)).map E.val).tower_top (A := K)).isAlgebraic
  have hT := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
  have w254762 : x ∈ IntermediateField.adjoin K (E : Set Ω) := by
    induction hx using IntermediateField.adjoin_induction with
    | mem z hz =>
      obtain ⟨y, rfl⟩ := hz
      exact IntermediateField.algebraMap_mem _ y
    | algebraMap e => exact IntermediateField.subset_adjoin K _ e.2
    | add _ _ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | inv _ _ h => exact inv_mem h
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  have hxA : x ∈ Subalgebra.toSubmodule (Algebra.adjoin K (E : Set Ω)) := by
    rw [← hT]
    exact w254762
  have hsub : (Submonoid.closure (E : Set Ω) : Set Ω) ⊆ E := fun z hz => by
    induction hz using Submonoid.closure_induction with
    | mem z h => exact h
    | one => exact one_mem E
    | mul _ _ _ _ h₁ h₂ => exact mul_mem h₁ h₂
  rw [Algebra.adjoin_eq_span] at hxA
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 (Submodule.span_mono hsub hxA)
  refine ⟨n, fun i => ⟨g i, (g i).2⟩, f, ?_⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm]

end w647378

public theorem w359863 : w133438 := by
  intro L K _ _ _ _ w N hN hK
  classical
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have w452736 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have w237831 : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have w397038 : ∀ c : L, w.valuation L c < 1 → w.valuation L c ≤ w.valuation L π := by
    intro c hc
    by_cases h0 : w.valuation L c = 0
    · rw [h0]; exact zero_le'
    · rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at hc
      rw [hπ, ← WithZero.exp_log h0, WithZero.exp_le_exp]
      omega
  let Ω := AlgebraicClosure K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap L Ω π) hN
  have w372585 : IsIntegral L α :=
    ⟨X ^ N - C π, monic_X_pow_sub_C _ hN.ne', by simp [eval₂_sub, eval₂_X_pow, eval₂_C, hα]⟩
  let E := IntermediateField.adjoin L {α}
  haveI : FiniteDimensional L E := IntermediateField.adjoin.finiteDimensional w372585
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap L E).injective
  haveI : FiniteDimensional ℚ E := Module.Finite.trans L E
  haveI : NumberField E := ⟨⟩
  let w936043 := IntermediateField.adjoin E (Set.range (algebraMap K Ω))
  let φ : K →+* w936043 := (algebraMap K Ω).codRestrict w936043 (fun y => IntermediateField.subset_adjoin _ _ ⟨y, rfl⟩)
  have hsum : ∀ x : w936043, ∃ (n : ℕ) (e : Fin n → E) (y : Fin n → K),
      x = ∑ i, algebraMap E w936043 (e i) * φ (y i) := by
    intro x
    obtain ⟨n, e, y, h⟩ := w349924 E x.2
    refine ⟨n, e, y, Subtype.ext ?_⟩
    rw [h]
    push_cast
    rfl
  have hcomp : w765773 (algebraMap L E) (algebraMap L K) (algebraMap E w936043) φ := by
    refine ⟨?_, ?_, ?_⟩
    · ext l
      show algebraMap K Ω (algebraMap L K l) = ((algebraMap L E l : E) : Ω)
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    · rw [toAlgebra_algebraMap, toAlgebra_algebraMap]
      intro n x hx
      exact LinearIndependent.of_comp w936043.val.toLinearMap
        ((w707704 hK E).linearIndependent_right' hx)
    · rw [eq_top_iff]
      intro x _
      obtain ⟨n, e, y, rfl⟩ := hsum x
      exact sum_mem fun i _ => mul_mem (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        (Subfield.subset_closure (Or.inr ⟨_, rfl⟩))
  letI : Algebra K w936043 := φ.toAlgebra
  haveI : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨Q, w703124, w000446⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) w.asIdeal
  have w307765 : Q ≠ ⊥ := by
    rintro rfl
    apply w.ne_bot
    rw [w000446.over]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 L) (𝓞 E))
  let w' : HeightOneSpectrum (𝓞 E) := ⟨Q, w703124.isPrime, w307765⟩
  haveI : w'.asIdeal.LiesOver w.asIdeal := w000446
  have w448920 : w886516 w w' := fun c => by
    rw [← HeightOneSpectrum.valuation_liesOver E w w' c]
    exact pow_lt_one_iff
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  let t : E := ⟨α, IntermediateField.mem_adjoin_simple_self L α⟩
  have ht : t ^ N = algebraMap L E π := Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hα)
  set t' : w936043 := algebraMap E w936043 t with ht'
  have w107972 : ∀ p : L[X], ((aeval t' (p.map (algebraMap L K)) : w936043) : Ω) = aeval α p := by
    intro p
    rw [aeval_def, aeval_def]
    have h1 := Polynomial.hom_eval₂ (p.map (algebraMap L K)) (algebraMap K w936043) (w936043.val : w936043 →+* Ω) t'
    have h2 : (w936043.val : w936043 →+* Ω).comp (algebraMap K w936043) = algebraMap K Ω := RingHom.ext fun _ => rfl
    rw [h2] at h1
    refine h1.trans ?_
    rw [eval₂_map, ← IsScalarTower.algebraMap_eq L K Ω]
    rfl
  have hgen : IntermediateField.adjoin K {t'} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨n, e, y, rfl⟩ := hsum x
    refine sum_mem fun i _ => mul_mem ?_ (IntermediateField.algebraMap_mem _ (y i))
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff L (e i : Ω)).1 (e i).2
    have hmem : ∀ p : L[X], aeval t' (p.map (algebraMap L K)) ∈ IntermediateField.adjoin K {t'} :=
      fun p => IntermediateField.algebra_adjoin_le_adjoin K _ (Polynomial.aeval_mem_adjoin_singleton K t')
    by_cases hs : aeval α s = 0
    · have he : algebraMap E w936043 (e i) = 0 := by
        apply Subtype.ext
        show ((e i : E) : Ω) = 0
        rw [hrs, hs, div_zero]
      rw [he]
      exact zero_mem _
    · have hB : aeval t' (s.map (algebraMap L K)) ≠ 0 := fun h => hs (by rw [← w107972, h]; rfl)
      have he : algebraMap E w936043 (e i) = aeval t' (r.map (algebraMap L K)) / aeval t' (s.map (algebraMap L K)) := by
        rw [eq_div_iff hB]
        apply Subtype.ext
        rw [MulMemClass.coe_mul, w107972, w107972]
        show ((e i : E) : Ω) * aeval α s = aeval α r
        rw [hrs, div_mul_cancel₀ _ hs]
      rw [he]
      exact div_mem (hmem r) (hmem s)
  exact ⟨E, w936043, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, w', π, t,
    hcomp, w448920, w452736, w237831, w397038, ht, hgen⟩

end w439130.w611278.w681870.w247410
