module
public import P.M38405

@[expose] public section

noncomputable section
namespace w439130.w611278.Dual
namespace w506709
open Module

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra w687479 F]
  {a : L →+* w687479} {ψ : K →+* F}

theorem w964566 {E : Type} [Field E] (s : Set E) :
    Subfield.closure (((↑) : Subfield.closure s → E) ⁻¹' s) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  induction hx using Subfield.closure_induction with
  | mem x hx => exact Subfield.subset_closure hx
  | one => exact one_mem _
  | add x y _ _ ihx ihy => exact add_mem ihx ihy
  | neg x _ ih => exact neg_mem ih
  | inv x _ ih => exact inv_mem ih
  | mul x y _ _ ihx ihy => exact mul_mem ihx ihy

theorem w165952 (hψ : w475692 a ψ) {n : ℕ} {x : Fin n → K}
    (hx : LinearIndependent L x) : LinearIndependent w687479 (ψ ∘ x) := by
  have h := hψ.2.1
  have e₁ : (algebraMap L K).toAlgebra = ‹Algebra L K› := Algebra.algebra_ext _ _ fun _ => rfl
  have e₂ : (algebraMap w687479 F).toAlgebra = ‹Algebra w687479 F› := Algebra.algebra_ext _ _ fun _ => rfl
  rw [e₁, e₂] at h
  exact h n x hx

theorem w019208 (hψ : w475692 a ψ) (x : K) (hx : IsAlgebraic L x) :
    x ∈ Set.range (algebraMap L K) := by
  have hz : IsIntegral w687479 (ψ x) := by
    obtain ⟨p, hp0, hpx⟩ := hx
    refine IsAlgebraic.isIntegral ⟨p.map a, (Polynomial.map_ne_zero_iff a.injective).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hψ.1, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hpx, map_zero]
  have hfin := IntermediateField.adjoin.finiteDimensional hz
  have hbot :=
    IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (IntermediateField.adjoin w687479 {ψ x})
  obtain ⟨q, hq⟩ : ψ x ∈ Set.range (algebraMap w687479 F) :=
    IntermediateField.mem_bot.1 (hbot ▸ IntermediateField.mem_adjoin_simple_self w687479 (ψ x))
  by_contra hnot
  have hli : LinearIndependent L ![(1 : K), x] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    simp only [Algebra.smul_def, mul_one] at hst
    by_cases ht : t = 0
    · subst ht
      simp only [map_zero, zero_mul, add_zero, map_eq_zero_iff _ (algebraMap L K).injective] at hst
      exact ⟨hst, rfl⟩
    · exfalso
      have ht' : algebraMap L K t ≠ 0 := (map_ne_zero_iff _ (algebraMap L K).injective).2 ht
      refine hnot ⟨-(s / t), ?_⟩
      have hx' : x = -algebraMap L K s / algebraMap L K t := by
        rw [eq_div_iff ht']
        linear_combination hst
      rw [hx', map_neg, map_div₀, neg_div]
  have h0 := Fintype.linearIndependent_iff.1 (w165952 hψ hli) ![q, -1]
    (by simp [Fin.sum_univ_two, Algebra.smul_def, hq]) 1
  simp at h0

theorem w800860 (hψ : w475692 a ψ) (x : F) :
    ∃ L₁ : IntermediateField ℚ w687479, FiniteDimensional ℚ L₁ ∧
      x ∈ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) := by
  have hx : x ∈ Subfield.closure (Set.range (algebraMap w687479 F) ∪ Set.range ψ) := by
    rw [hψ.2.2]; exact Subfield.mem_top x
  have mono : ∀ {L₁ L₂ : IntermediateField ℚ w687479}, L₁ ≤ L₂ →
      Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) ≤
        Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₂) := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))
  induction hx using Subfield.closure_induction with
  | mem x hx =>
    rcases hx with ⟨c, rfl⟩ | ⟨y, rfl⟩
    · have hc : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
      exact ⟨IntermediateField.adjoin ℚ {c}, IntermediateField.adjoin.finiteDimensional hc,
        Subfield.subset_closure (Or.inr ⟨c, IntermediateField.mem_adjoin_simple_self ℚ c, rfl⟩)⟩
    · exact ⟨⊥, inferInstance, Subfield.subset_closure (Or.inl ⟨y, rfl⟩)⟩
  | one => exact ⟨⊥, inferInstance, one_mem _⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨L₁, h₁, hx₁⟩ := ihx
    obtain ⟨L₂, h₂, hy₂⟩ := ihy
    exact ⟨L₁ ⊔ L₂, inferInstance, add_mem (mono le_sup_left hx₁) (mono le_sup_right hy₂)⟩
  | neg x _ ih =>
    obtain ⟨L₁, h₁, hx₁⟩ := ih
    exact ⟨L₁, h₁, neg_mem hx₁⟩
  | inv x _ ih =>
    obtain ⟨L₁, h₁, hx₁⟩ := ih
    exact ⟨L₁, h₁, inv_mem hx₁⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨L₁, h₁, hx₁⟩ := ihx
    obtain ⟨L₂, h₂, hy₂⟩ := ihy
    exact ⟨L₁ ⊔ L₂, inferInstance, mul_mem (mono le_sup_left hx₁) (mono le_sup_right hy₂)⟩

theorem w698771 (hψ : w475692 a ψ) (S : Finset F) (C : Finset w687479) :
    ∃ L₁ : IntermediateField ℚ w687479, FiniteDimensional ℚ L₁ ∧ (C : Set w687479) ⊆ L₁ ∧
      Set.range a ⊆ L₁ ∧
        (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) := by
  classical
  have mono : ∀ {L₁ L₂ : IntermediateField ℚ w687479}, L₁ ≤ L₂ →
      Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₁) ≤
        Subfield.closure (Set.range ψ ∪ algebraMap w687479 F '' L₂) := fun h =>
    Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))
  let f : L →ₐ[ℚ] w687479 := a.toRatAlgHom
  have hf : FiniteDimensional ℚ f.fieldRange :=
    (AlgEquiv.ofInjectiveField f).toLinearEquiv.finiteDimensional
  have hC : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (C : Set w687479)) :=
    IntermediateField.finiteDimensional_adjoin fun c _ => Algebra.IsIntegral.isIntegral c
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨IntermediateField.adjoin ℚ (C : Set w687479) ⊔ f.fieldRange, inferInstance,
      fun c hc =>
        le_sup_left (α := IntermediateField ℚ w687479) (IntermediateField.subset_adjoin ℚ _ hc),
      fun _ ⟨y, hy⟩ => le_sup_right (α := IntermediateField ℚ w687479) ⟨y, hy⟩, by simp⟩
  | insert x S _ ih =>
    obtain ⟨L₁, h₁, hC₁, ha₁, hS₁⟩ := ih
    obtain ⟨L₂, h₂, hx₂⟩ := w800860 hψ x
    refine ⟨L₁ ⊔ L₂, inferInstance, hC₁.trans (le_sup_left (α := IntermediateField ℚ w687479)),
      ha₁.trans (le_sup_left (α := IntermediateField ℚ w687479)), ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨mono le_sup_right hx₂, hS₁.trans (mono le_sup_left)⟩

end w506709
end w439130.w611278.Dual
