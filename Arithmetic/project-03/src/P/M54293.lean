module
public import P.M67380
public import P.M84555
public import Mathlib.FieldTheory.AlgebraicClosure

noncomputable section
namespace w439130.w611278.w561494.w579866
open NumberField w681870 Dual w736610

public theorem w288337 : w572506 := by
  intro hF L K F _ _ _ _ _ _ a ψ w005232 g m O hcov w820497
  classical
  obtain ⟨c, 𝒮, hc0, hcover, hreg⟩ := hcov
  obtain ⟨hfin, w974735⟩ := hF.w539082 L K F a ψ w005232
  obtain ⟨L₁, hL₁, w916902, hra, hS⟩ := hfin (𝒮.biUnion id) {c}
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let a₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  have hxb : v359387 L (fun j => (m.coord j : K)) := ((hF.w566188 L K g).1 m).1
  have hab : (algebraMap L₁ w687479).comp a₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨K', _, _, _, hK'⟩ := (w974735 L₁ a₁ (algebraMap L₁ w687479) hab).1
  obtain ⟨ψ', w754823, w943461, hrange⟩ := (w974735 L₁ a₁ (algebraMap L₁ w687479) hab).2 K' hK'
  have w395796 : c ∈ L₁ := w916902 (Finset.mem_coe.2 (Finset.mem_singleton_self c))
  have w363611 : ψ' (algebraMap L₁ K' ⟨c, w395796⟩) = algebraMap w687479 F c := by
    rw [← RingHom.comp_apply, w754823.1]; rfl
  have w404947 : ∀ y : K, ψ' (algebraMap K K' y) = ψ y := fun y => by rw [← RingHom.comp_apply, w943461]
  have w526254 : ∀ S ∈ 𝒮, ∀ z ∈ S, z ∈ ψ'.fieldRange := by
    intro S w813340 z hz
    have hz' : z ∈ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) :=
      hS (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨S, w813340, hz⟩))
    rw [hrange]
    refine Subfield.closure_mono (Set.union_subset_union_right _ ?_) hz'
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, ⟨⟨q, hq⟩, rfl⟩, rfl⟩
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map ψ).exists_le_valuationSubring
  have w699123 : ∀ y ∈ O, ψ y ∈ B := fun y hy => by
    have := hB.1 (show ψ y ∈ (O.toLocalSubring.map ψ).toSubring by
      rw [LocalSubring.map_toSubring]; exact ⟨y, hy, rfl⟩)
    exact this
  have w290141 : ∀ q : w687479, algebraMap w687479 F q ∈ B := by
    intro q
    letI := a.toAlgebra
    have hq : IsIntegral L q := ((w224607 a).isAlgebraic q).isIntegral
    let φ : L →+* B := (ψ.comp (algebraMap L K)).codRestrict B fun l => w699123 _ (w820497 l)
    have hφ : (algebraMap B F).comp φ = (algebraMap w687479 F).comp (algebraMap L w687479) := by
      ext l; exact RingHom.congr_fun w005232.1 l
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq φ (algebraMap w687479 F) hφ hq)
    rw [← hy]; exact y.2
  let O' : ValuationSubring K' := B.comap ψ'
  have w473505 : O'.comap (algebraMap K K') = O := by
    ext y
    show ψ' (algebraMap K K' y) ∈ B ↔ y ∈ O
    rw [w404947]
    exact ⟨fun h => w620306 ψ O B hB h, w699123 y⟩
  have w833902 : ∀ l : L₁, algebraMap L₁ K' l ∈ O' := fun l => by
    show ψ' (algebraMap L₁ K' l) ∈ B
    rw [← RingHom.comp_apply, w754823.1]; exact w290141 _
  have halg : Algebra.IsAlgebraic K K' := by
    refine ⟨fun z => ?_⟩
    have hz : z ∈ Subfield.closure (Set.range (algebraMap L₁ K') ∪ Set.range (algebraMap K K')) :=
      hK'.2.2 ▸ Subfield.mem_top z
    rw [← mem_algebraicClosure_iff]
    refine (Subfield.closure_le (t := (algebraicClosure K K').toSubfield)).2 ?_ hz
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · show algebraMap L₁ K' l ∈ algebraicClosure K K'
      rw [mem_algebraicClosure_iff]
      have w717807 : (letI := a.toAlgebra; IsAlgebraic L (l : w687479)) := (w224607 a).isAlgebraic _
      obtain ⟨p, hp0, hp⟩ := w717807
      have h1 : p.eval₂ a₁ l = 0 := (algebraMap L₁ w687479).injective (by
        rw [Polynomial.hom_eval₂, hab, map_zero]; exact hp)
      refine ⟨p.map (algebraMap L K), (Polynomial.map_ne_zero_iff (algebraMap L K).injective).2 hp0, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hK'.1, ← Polynomial.hom_eval₂, h1, map_zero]
    · exact (algebraicClosure K K').algebraMap_mem k
  obtain ⟨S, w813340, hSB⟩ := hcover B
  have hpre : ∀ z ∈ S, ∃ y ∈ O', ψ' y = z := fun z hz => by
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 (w526254 S w813340 z hz)
    exact ⟨y, hSB _ hz, rfl⟩
  obtain ⟨n, A, f, hmem, heq⟩ := hreg S w813340
  choose A' hA' w505694 using fun j => hpre _ (hmem j).1
  choose f' hf' w213258 using fun j i => hpre _ ((hmem j).2 i)
  refine ⟨L₁, K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, a₁, O', ⟨c, w395796⟩,
    n, A', f', hK', halg, w473505, w833902, fun h => hc0 (congrArg Subtype.val h), fun j => ⟨hA' j, fun i => hf' j i⟩, ?_⟩
  have hsum := ((hF.w188922 L₁ K' w687479 F (algebraMap L₁ w687479) ψ' g (n + 1)
    (Fin.cons (algebraMap L₁ K' ⟨c, w395796⟩ * algebraMap K K' (m.coeff : K)) fun j => -A' j)
    (Fin.cons (algebraMap K K' ∘ fun j => (m.coord j : K)) f') w754823.1).2 (w224607 _)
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

end w439130.w611278.w561494.w579866
