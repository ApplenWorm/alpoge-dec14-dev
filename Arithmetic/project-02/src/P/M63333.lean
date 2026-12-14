import P.M74189

noncomputable section
namespace w439130.w618655.w770803
open w902588

section
variable {E R₁ R₂ : Type} [Field E] [Field R₁] [Field R₂] [Algebra R₁ E] [Algebra R₂ E]

def v926054 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) : R₁ →+* R₂ where
  toFun a := (h a).choose
  map_one' := (algebraMap R₂ E).injective (by rw [(h 1).choose_spec, map_one, map_one])
  map_mul' a b := (algebraMap R₂ E).injective (((h (a * b)).choose_spec).trans ((map_mul _ a b).trans (by
    rw [map_mul, (h a).choose_spec, (h b).choose_spec])))
  map_zero' := (algebraMap R₂ E).injective (by rw [(h 0).choose_spec, map_zero, map_zero])
  map_add' a b := (algebraMap R₂ E).injective (((h (a + b)).choose_spec).trans ((map_add _ a b).trans (by
    rw [map_add, (h a).choose_spec, (h b).choose_spec])))

theorem w950724 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) (a : R₁) :
    algebraMap R₂ E (v926054 h a) = algebraMap R₁ E a := (h a).choose_spec

theorem w532189 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : IsAlgebraic R₁ x) : IsAlgebraic R₂ x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map (v926054 h), (Polynomial.map_ne_zero_iff (v926054 h).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at he
  have hc : (algebraMap R₂ E).comp (v926054 h) = algebraMap R₁ E := RingHom.ext fun a => w950724 h a
  rw [hc]
  exact he

theorem w979991 (h : ∀ a : R₁, ∃ b : R₂, algebraMap R₂ E b = algebraMap R₁ E a) {x : E}
    (hx : Transcendental R₂ x) : Transcendental R₁ x := fun ha => hx (w532189 h ha)

end

end w770803

open w770803 in
theorem w133114 : w769395 := by
  intro γ τ hτ
  set F := IntermediateField.adjoin ℚ (Set.range γ) with hF
  have hind : AlgebraicIndepOn F id ({τ} : Set ℂ) := algebraicIndependent_unique_type_iff.2 hτ
  obtain ⟨B, w195085, hB⟩ := exists_isTranscendenceBasis_superset hind
  have w358138 : τ ∈ B := w195085 rfl
  set S0 : Set ℂ := ((↑) : B → ℂ) '' {(⟨τ, w358138⟩ : B)}ᶜ with hS0
  have w627932 : Transcendental (Algebra.adjoin F S0) τ :=
    ((AlgebraicIndependent.iff_transcendental_adjoin_image (⟨τ, w358138⟩ : B)).1 hB.1).2
  have w177318 : Transcendental (IntermediateField.adjoin F S0) τ :=
    IntermediateField.transcendental_adjoin_iff.2 w627932
  set K' : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range γ ∪ S0) with hK'
  have w379302 : ∀ x ∈ F, x ∈ K' := fun x hx =>
    IntermediateField.adjoin.mono ℚ _ _ Set.subset_union_left hx
  have w418112 : ∀ x ∈ S0, x ∈ K' := fun x hx => IntermediateField.subset_adjoin ℚ _ (Or.inr hx)
  have w821569 : ∀ x ∈ K', x ∈ IntermediateField.adjoin F S0 := by
    intro x hx
    have : K' ≤ (IntermediateField.adjoin F S0).restrictScalars ℚ := by
      rw [hK', IntermediateField.adjoin_le_iff]
      rintro y (⟨i, rfl⟩ | hy)
      · exact (IntermediateField.adjoin F S0).algebraMap_mem
          (⟨γ i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : F)
      · exact IntermediateField.subset_adjoin F S0 hy
    exact this hx
  have w674389 : Transcendental K' τ := w979991 (R₂ := IntermediateField.adjoin F S0)
    (fun (a : K') => ⟨⟨(a : ℂ), w821569 a a.2⟩, rfl⟩) w177318
  set w763331 := algebraicClosure K' ℂ with w262360
  have w003158 : Transcendental w763331 τ := fun ha => w674389 (ha.restrictScalars K')
  have w883045 : ∀ x ∈ K', x ∈ w763331 := fun x hx => w763331.algebraMap_mem (⟨x, hx⟩ : K')
  let L : Subfield ℂ := w763331.toSubfield
  have hL : ∀ x, x ∈ L ↔ x ∈ w763331 := fun x => Iff.rfl
  have w288949 : IsAlgClosed w763331 := (algebraicClosure.isAlgClosure K' ℂ).isAlgClosed
  refine ⟨L, ⟨?_, ?_, inferInstance, ?_, ?_⟩, fun i => (hL _).2 (w883045 _ (w379302 _
    (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)))⟩
  · exact (RingHom.charZero_iff (algebraMap L ℂ).injective).2 inferInstance
  · exact w288949
  · exact w979991 (R₂ := w763331) (fun (a : L) => ⟨⟨(a : ℂ), (hL _).1 a.2⟩, rfl⟩) w003158
  ·
    have halg := hB.isAlgebraic_field
    refine ⟨fun x => w532189 (R₁ := IntermediateField.adjoin F (Set.range ((↑) : B → ℂ)))
      (fun (a : IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))) => ⟨⟨(a : ℂ), ?_⟩, rfl⟩)
      (halg.isAlgebraic x)⟩
    have hmem : ∀ y ∈ L, y ∈ IntermediateField.adjoin L {τ} := fun y hy =>
      (IntermediateField.adjoin L {τ}).algebraMap_mem (⟨y, hy⟩ : L)
    have hsub : (IntermediateField.adjoin F (Set.range ((↑) : B → ℂ))).toSubfield ≤
        (IntermediateField.adjoin L {τ}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
      rintro y (⟨c, rfl⟩ | ⟨b, rfl⟩)
      · exact hmem _ ((hL _).2 (w883045 _ (w379302 _ c.2)))
      · by_cases hb : (b : ℂ) = τ
        · rw [hb]
          exact IntermediateField.mem_adjoin_simple_self L τ
        · refine hmem _ ((hL _).2 (w883045 _ (w418112 _ ⟨b, ?_, rfl⟩)))
          intro hb'
          exact hb (congrArg Subtype.val (Set.mem_singleton_iff.1 hb'))
    exact hsub a.2

end w439130.w618655
