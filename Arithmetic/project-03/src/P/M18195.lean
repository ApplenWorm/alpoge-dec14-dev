module
public import P.M01911

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w022137
open NumberField
open scoped NNReal

public theorem w376060 : w254637 := by
  intro w098618 w397415 L K F _ _ _ _ _ _ a ψ w005232 g s v T S w573381 hT
  classical
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap w687479 F).injective
  obtain ⟨hfin, w974735⟩ := w397415 L K F a ψ w005232
  obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin (S ∪ Finset.univ.image T) ∅
  haveI : FiniteDimensional ℚ L₁ := hL₁
  haveI : NumberField L₁ := ⟨⟩
  let b₁ : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
  let a₁ : L₁ →+* w687479 := algebraMap L₁ w687479
  have hab₁ : a₁.comp b₁ = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K₁, _, _, _, hK₁⟩, w312399⟩ := w974735 L₁ b₁ a₁ hab₁
  obtain ⟨ψ₁, w046261, hψ₁, w087361⟩ := w312399 K₁ hK₁
  have hS₁ : ∀ z ∈ (S ∪ Finset.univ.image T : Finset F), z ∈ ψ₁.fieldRange := by
    intro z hz
    rw [w087361]
    exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
      (show (L₁ : Set w687479) ⊆ Set.range a₁ from fun c hc => ⟨⟨c, hc⟩, rfl⟩))) (hS hz)
  choose T₁ hT₁ using fun i => RingHom.mem_fieldRange.mp (hS₁ (T i) (by simp))
  have w414016 : ψ₁ ∘ T₁ = T := funext hT₁
  have hB₁ : v359387 L₁ T₁ := (w098618 L₁ K₁ F a₁ ψ₁ w046261 g 0 T₁).1.mpr (by rw [w414016]; exact hT)
  haveI : FiniteDimensional (IntermediateField.adjoin L₁ (Set.range T₁)) K₁ := hB₁.2
  let w892533 := Module.finBasis (IntermediateField.adjoin L₁ (Set.range T₁)) K₁
  let bQ := Module.finBasis ℚ L₁
  let f : L₁ →+* F := (algebraMap w687479 F).comp a₁
  let G : Finset F := Finset.univ.image (fun i => ψ₁ (T₁ i)) ∪ Finset.univ.image (fun k => ψ₁ (w892533 k)) ∪
    Finset.univ.image (fun k => f (bQ k))
  obtain ⟨w305071, π, w707638, hπ, -, -, w107972⟩ := w573381.level G
  have w756138 : ∀ c : L₁, f c ∈ w305071 := by
    intro c
    rw [← bQ.sum_repr c, map_sum]
    exact sum_mem fun k _ => by
      rw [map_rat_smul]
      exact SubfieldClass.qsmul_mem w305071 _ (w707638 (by simp [G]))
  have w856790 : ∀ y : K₁, ψ₁ y ∈ w305071 := by
    let P : IntermediateField L₁ K₁ := (w305071.comap ψ₁).toIntermediateField fun c => by
      show ψ₁ (algebraMap L₁ K₁ c) ∈ w305071
      rw [← RingHom.comp_apply, w046261.1]
      exact w756138 c
    have hM : IntermediateField.adjoin L₁ (Set.range T₁) ≤ P := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      exact w707638 (by simp [G])
    intro y
    rw [← w892533.sum_repr y, map_sum]
    refine sum_mem fun k _ => ?_
    rw [Algebra.smul_def, map_mul]
    exact mul_mem (hM (w892533.repr y k).2) (w707638 (by simp [G]))
  let L' : IntermediateField ℚ w687479 := L₁ ⊔ IntermediateField.adjoin ℚ {π}
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {π}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral π)
  haveI : FiniteDimensional ℚ L' := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField L' := ⟨⟩
  have w442987 : L₁ ≤ L' := le_sup_left
  have w289109 : π ∈ L' := (le_sup_right : IntermediateField.adjoin ℚ {π} ≤ L₁ ⊔ IntermediateField.adjoin ℚ {π})
    (IntermediateField.mem_adjoin_simple_self ℚ π)
  have w128409 : ∀ c : L', algebraMap w687479 F (c : w687479) ∈ w305071 := by
    let Q : IntermediateField ℚ w687479 := (w305071.comap (algebraMap w687479 F)).toIntermediateField fun r => by
      show algebraMap w687479 F (algebraMap ℚ w687479 r) ∈ w305071
      rw [eq_ratCast (algebraMap ℚ w687479) r, map_ratCast]
      exact SubfieldClass.ratCast_mem w305071 r
    have hQ : L' ≤ Q := sup_le (fun c hc => w756138 ⟨c, hc⟩) (IntermediateField.adjoin_simple_le_iff.mpr hπ)
    exact fun c => hQ c.2
  let b : L →+* L' := a.codRestrict L' fun x => w442987 (hra ⟨x, rfl⟩)
  let a' : L' →+* w687479 := algebraMap L' w687479
  have hab : a'.comp b = a := RingHom.ext fun _ => rfl
  obtain ⟨⟨K', _, _, _, hK'⟩, w264725⟩ := w974735 L' b a' hab
  obtain ⟨ψ', w754823, w943461, hrange⟩ := w264725 K' hK'
  refine ⟨L', K', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, b, a', ψ', hK', hab,
    w754823, w943461, ?_, ?_⟩
  · intro z hz
    have h1 := hS (show z ∈ ((S ∪ Finset.univ.image T : Finset F) : Set F) by simp [Finset.mem_coe.mp hz])
    have h2 : z ∈ ψ'.fieldRange := by
      rw [hrange]
      exact Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono
        (show (L₁ : Set w687479) ⊆ Set.range a' from fun c hc => ⟨⟨c, w442987 hc⟩, rfl⟩))) h1
    exact RingHom.mem_fieldRange.mp h2
  · intro x
    have hx : ψ' x ∈ w305071 := by
      have h1 : ψ' x ∈ ψ'.fieldRange := RingHom.mem_fieldRange.mpr ⟨x, rfl⟩
      rw [hrange] at h1
      refine (Subfield.closure_le.mpr ?_) h1
      rintro _ (⟨y, rfl⟩ | ⟨_, ⟨c, rfl⟩, rfl⟩)
      · rw [← hψ₁]
        exact w856790 _
      · exact w128409 c
    by_cases h0 : ψ' x = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨n, hn⟩ := w107972 _ hx h0
      refine ⟨⟨π, w289109⟩ ^ n, ?_⟩
      rw [hn, map_zpow₀, map_zpow₀]
      rfl

end w022137
end w439130.w611278.Dual
