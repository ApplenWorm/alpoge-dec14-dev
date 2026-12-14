import P.M03102

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w355570
open w772194 (v506607 w142498)

theorem w398766 {E B : Type*} {q : E → B} {F : Set B} (hF : F.Finite) {d : ℕ}
    (h : ∀ b ∈ F, (q ⁻¹' {b}).encard = d) : (q ⁻¹' F).encard = d * F.encard := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simp
  | @insert b F hb _ ih =>
    rw [encard_insert_of_notMem hb, insert_eq, preimage_union,
      encard_union_eq ((disjoint_singleton_left.mpr hb).preimage q), h b (mem_insert b F),
      ih fun c hc => h c (mem_insert_of_mem b hc), mul_add, mul_one, add_comm]

theorem w101348 {A E B : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace B]
    {ϖ : A → E} {q : E → B} {S : Set B} (hq : IsCoveringMapOn q S) (hf : ∀ b ∈ S, (q ⁻¹' {b}).Finite)
    (hϖ : IsCoveringMapOn ϖ (q ⁻¹' S)) : IsCoveringMapOn (q ∘ ϖ) S := by
  intro b hb
  obtain ⟨O, σ, hbO, hσ, w359668⟩ := w242501 hq hb
  have hS (x : q ⁻¹' {b}) : x.1 ∈ q ⁻¹' S := by
    rw [mem_preimage, (x.2 : q x = b)]
    exact hb
  choose W τ hxW hτ _ using fun x : q ⁻¹' {b} => w242501 hϖ (hS x)
  have : Finite (q ⁻¹' {b}) := hf b hb
  let O' : Set B := O ∩ ⋂ x, O ∩ σ x ⁻¹' W x
  have w494166 : IsOpen O' := hσ.isOpen.inter <| isOpen_iInter_of_finite fun x =>
    (hσ.continuousOn x).isOpen_inter_preimage hσ.isOpen (hτ x).isOpen
  have w063837 : b ∈ O' := ⟨hbO, mem_iInter.mpr fun x => ⟨hbO, by rw [mem_preimage, w359668]; exact hxW x⟩⟩
  have hW (x : q ⁻¹' {b}) {c : B} (hc : c ∈ O') : σ x c ∈ W x := (mem_iInter.mp hc.2 x).2
  have hσ' := hσ.mono w494166 inter_subset_left
  have hτ' (x : q ⁻¹' {b}) : w964126 ϖ (σ x '' O') (τ x) :=
    (hτ x).mono (hσ'.isOpen_image x) (by rintro _ ⟨c, hc, rfl⟩; exact hW x hc)
  refine w964126.w976565 (σ := fun (z : Σ x : q ⁻¹' {b}, ϖ ⁻¹' {x.1}) c => τ z.1 z.2 (σ z.1 c))
    ⟨w494166, ?_, fun z => ?_, fun z => ?_, fun c hc => ⟨fun z _ => ?_, ?_, fun a ha => ?_⟩⟩ w063837
  · refine hσ'.continuousOn_proj.comp (fun a ha => ?_) fun a ha => ha
    have ha' : ϖ a ∈ ⋃ x, σ x '' O' := hσ'.v415167 ▸ ha
    obtain ⟨x, hx⟩ := mem_iUnion.mp ha'
    have ho : IsOpen (ϖ ⁻¹' (σ x '' O')) := by
      rw [(hτ' x).v415167]
      exact isOpen_iUnion (hτ' x).isOpen_image
    exact ((hτ' x).continuousOn_proj.continuousAt (ho.mem_nhds hx)).continuousWithinAt
  · exact ((hτ z.1).continuousOn z.2).comp (hσ'.continuousOn z.1) fun c hc => hW z.1 hc
  · rw [← image_image (τ z.1 z.2) (σ z.1)]
    exact (hτ' z.1).isOpen_image z.2
  · change q (ϖ (τ z.1 z.2 (σ z.1 c))) = c
    rw [(hτ z.1).v055241 z.2 (hW z.1 hc), hσ'.v055241 z.1 hc]
  · rintro ⟨x, i⟩ - ⟨y, k⟩ - e
    have e' : τ x i (σ x c) = τ y k (σ y c) := e
    obtain rfl : x = y := (hσ'.bijOn c hc).injOn (mem_univ x) (mem_univ y) <|
      ((hτ x).v055241 i (hW x hc)).symm.trans ((congrArg ϖ e').trans ((hτ y).v055241 k (hW y hc)))
    rw [((hτ x).bijOn _ (hW x hc)).injOn (mem_univ i) (mem_univ k) e']
  · obtain ⟨x, -, hx⟩ := (hσ'.bijOn c hc).surjOn (show ϖ a ∈ q ⁻¹' {c} from ha)
    obtain ⟨i, -, hi⟩ := ((hτ x).bijOn _ (hW x hc)).surjOn (show a ∈ ϖ ⁻¹' {σ x c} from hx.symm)
    exact ⟨⟨x, i⟩, mem_univ _, hi⟩

end w439130.w705092.v776857.w355570
