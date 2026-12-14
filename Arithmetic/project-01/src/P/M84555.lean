module
public import P.M38405
public import P.M73065
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual

open NumberField IsDedekindDomain w681870 IntermediateField

namespace w736610

section w400494

variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K'] [Algebra K K']
  {b : L →+* L'} {g : ℕ} {x : Fin g → K}

theorem w652438 (hK : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) {c : K}
    (hc : c ∈ adjoin L (Set.range x)) : algebraMap K K' c ∈ adjoin L' (Set.range (algebraMap K K' ∘ x)) := by
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap L' K').comp b).toAlgebra
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w358817 : K →ₐ[L] K' := { algebraMap K K' with commutes' := fun l => RingHom.congr_fun hK.1 l }
  have h1 : w358817 c ∈ (adjoin L (Set.range x)).map w358817 := ⟨c, hc, rfl⟩
  rw [IntermediateField.adjoin_map] at h1
  have h2 : adjoin L (w358817 '' Set.range x) ≤ (adjoin L' (Set.range (algebraMap K K' ∘ x))).restrictScalars L := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
  exact h2 h1

theorem w993309 (hK : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (hfin : FiniteDimensional (adjoin L (Set.range x)) K) :
    FiniteDimensional (adjoin L' (Set.range (algebraMap K K' ∘ x))) K' := by
  set K₀ := adjoin L (Set.range x)
  set M := adjoin L' (Set.range (algebraMap K K' ∘ x))
  let e := Module.finBasis K₀ K
  let f : K₀ →+* M := ((algebraMap K K').comp (algebraMap K₀ K)).codRestrict M fun c => w652438 hK c.2
  have hint : ∀ i, IsIntegral M (algebraMap K K' (e i)) := fun i =>
    IsIntegral.map_of_comp_eq f (algebraMap K K') (RingHom.ext fun _ => rfl) (IsIntegral.of_finite K₀ (e i))
  let N := adjoin M (Set.range (algebraMap K K' ∘ e))
  haveI : FiniteDimensional M N := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact hint i)
  have hN : N = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top z
    refine (Subfield.closure_le (t := N.toSubfield)).2 ?_ hz
    rintro _ (⟨q, rfl⟩ | ⟨k, rfl⟩)
    · exact N.algebraMap_mem ⟨algebraMap L' K' q, M.algebraMap_mem q⟩
    · rw [← e.sum_repr k, map_sum]
      refine sum_mem fun i _ => ?_
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (N.algebraMap_mem (f (e.repr k i))) (IntermediateField.subset_adjoin M _ ⟨i, rfl⟩)
  exact LinearEquiv.finiteDimensional ((IntermediateField.equivOfEq hN).trans IntermediateField.topEquiv).toLinearEquiv

theorem w574684 (hK : w765773 b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) (hx : v359387 L x) :
    v359387 L' (algebraMap K K' ∘ x) := by
  letI : Algebra L L' := b.toAlgebra
  exact ⟨w398652.w398623 L K L' K' x hK hx.1, w993309 hK hx.2⟩

end w400494

theorem w224607 {L : Type} [Field L] [NumberField L] (a : L →+* w687479) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L w687479) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L w687479 := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ w687479) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

theorem w620306 {K' F : Type} [Field K'] [Field F] (ψ : K' →+* F) (O : ValuationSubring K')
    (B : ValuationSubring F) (hB : O.toLocalSubring.map ψ ≤ B.toLocalSubring) {y : K'} (hy : ψ y ∈ B) : y ∈ O := by
  by_contra w598112
  have hy0 : y ≠ 0 := fun h => w598112 (h ▸ O.zero_mem)
  have hinv : y⁻¹ ∈ O := (O.mem_or_inv_mem y).resolve_left w598112
  obtain ⟨hle, hloc⟩ := hB
  have w338755 : ψ y⁻¹ ∈ (O.toLocalSubring.map ψ).toSubring := by
    rw [LocalSubring.map_toSubring]
    exact ⟨y⁻¹, hinv, rfl⟩
  let z : (O.toLocalSubring.map ψ).toSubring := ⟨ψ y⁻¹, w338755⟩
  have hunit : IsUnit (Subring.inclusion hle z) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨ψ y, hy⟩, Subtype.ext ?_⟩
    change ψ y⁻¹ * ψ y = 1
    rw [← map_mul, inv_mul_cancel₀ hy0, map_one]
  haveI := hloc
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 (isUnit_of_map_unit (Subring.inclusion hle) z hunit)
  obtain ⟨o, ho, w570174⟩ := Subring.mem_map.1 (show (w : F) ∈ O.toLocalSubring.toSubring.map ψ from w.2)
  have h1 : ψ (y⁻¹ * o) = ψ 1 := by
    rw [map_mul, w570174, map_one]
    exact congrArg Subtype.val hw
  have h2 := ψ.injective h1
  rw [inv_mul_eq_one₀ hy0] at h2
  exact w598112 (h2 ▸ ho)

end w736610

open w736610 in
public theorem w287911 : w288096 := by
  intro _ w630093 w748681 w862524 w397415 L K F _ _ _ _ _ _ a ψ w005232 g m hcov
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, w974735⟩ := w397415 L K F a ψ w005232
  obtain ⟨L₁, hL₁, w916902, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : v359387 L (fun j => (m.coord j : K)) := ((w748681 L K g).1 m).1
  refine ⟨L₁, inferInstance, inferInstance, a₁, fun L' K' _ _ _ _ _ b hK' => ?_⟩
  obtain ⟨a', ha'⟩ := (w862524 L₁ (algebraMap L₁ w687479)).2.2.2 L' b
  have hab : a'.comp (b.comp a₁) = a := by rw [← RingHom.comp_assoc, ha']; rfl
  obtain ⟨ψ', w754823, w943461, hrange⟩ := (w974735 L' (b.comp a₁) a' hab).2 K' hK'
  have w395796 : c ∈ L₁ := w916902 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have hc' : a' (b ⟨c, w395796⟩) = c := RingHom.congr_fun ha' ⟨c, w395796⟩
  have w363611 : ψ' (algebraMap L' K' (b ⟨c, w395796⟩)) = algebraMap w687479 F c := by
    rw [← RingHom.comp_apply, w754823.1, RingHom.comp_apply, hc']
  have w404947 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, w943461]
  have w526254 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S w813340 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, w813340, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨b ⟨q, hq⟩, RingHom.congr_fun ha' ⟨q, hq⟩⟩, rfl⟩
  refine ⟨b ⟨c, w395796⟩, fun O' w494166 _ => ?_, (map_ne_zero b).2 fun h => hc0 (congrArg Subtype.val h)⟩
  let w878349 : ValuationSubring K' := { O'.toSubring with mem_or_inv_mem' := w494166.1 }
  obtain ⟨B, hB⟩ := (w878349.toLocalSubring.map ψ').exists_le_valuationSubring
  obtain ⟨S, w813340, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (w526254 S w813340 z hz)
    exact ⟨y, w620306 ψ' w878349 B hB (hSB _ hz), rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S w813340
  choose A' hA' w505694 using fun j => hpre _ (hmem j).1
  choose f' hf' w213258 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨n, A', f', fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((w630093 L' K' w687479 F a' ψ' g (n + 1)
    (Fin.cons (algebraMap L' K' (b ⟨c, w395796⟩) * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') w754823.1).2 (w224607 a')
    ⟨_, w574684 hK' hxb⟩ ?_)
  · rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.cons_zero, Fin.cons_succ] at hsum
    rw [add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hsum
    simp only [v489398, neg_smul, neg_neg] at hsum
    rw [w219925.w876779, smul_smul]
    exact hsum
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, map_mul, map_neg, w363611, w404947, w505694]
    have hx' : ψ' ∘ (algebraMap K K' ∘ fun j => (m.coord j : K)) = fun j => ψ (m.coord j) :=
      funext fun j => w404947 _
    have hf'' : ∀ j, ψ' ∘ f' j = f j := fun j => funext (w213258 j)
    rw [hx']
    simp only [hf'']
    rw [heq]
    simp only [v489398, neg_smul, Finset.sum_neg_distrib, add_neg_cancel]

end w439130.w611278.Dual
