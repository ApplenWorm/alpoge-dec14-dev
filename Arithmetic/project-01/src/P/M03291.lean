module
public import P.M48802

@[expose] public section

noncomputable section
namespace w439130.w611278.v274497
open w439130.w611278.Dual w439130.w611278.w561494
open scoped NNReal Cardinal

namespace w102733

theorem w541597 (K : Type) [Field K] [Algebra K ℂ] [Countable K] (g : ℕ) :
    ∃ t : Fin g → ℂ, AlgebraicIndependent K t := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' K ℂ
  have : Infinite ι := by
    by_contra hfin
    have : Finite ι := not_infinite_iff_finite.mp hfin
    have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range x)) ℂ := hx.isAlgebraic
    have hA : #(Algebra.adjoin K (Set.range x)) ≤ ℵ₀ := by
      rw [← Cardinal.mk_congr hx.1.aevalEquiv.toEquiv]
      refine MvPolynomial.cardinalMk_le_max.trans (max_le (max_le ?_ ?_) le_rfl)
      · exact Cardinal.mk_le_aleph0
      · exact Cardinal.mk_le_aleph0
    have hC := (Algebra.IsAlgebraic.cardinalMk_le_max (Algebra.adjoin K (Set.range x)) ℂ).trans
      (max_le hA le_rfl)
    exact not_countable_complex (Cardinal.mk_le_aleph0_iff.mp (by simpa using hC)).to_set
  let e : Fin g ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  exact ⟨x ∘ e, hx.1.comp e e.injective⟩

variable {F : Type} [Field F] [Algebra w687479 F] [Algebra w687479 ℂ] {g : ℕ}

theorem w322776 {T : Fin g → F} (hT : v359387 w687479 T) {t : Fin g → ℂ}
    (ht : AlgebraicIndependent w687479 t) : ∃ a : F →ₐ[w687479] ℂ, a ∘ T = t := by
  obtain ⟨hind, hfin⟩ := hT
  have : Algebra.IsAlgebraic (IntermediateField.adjoin w687479 (Set.range T)) F := Algebra.IsAlgebraic.of_finite _ _
  let f : IntermediateField.adjoin w687479 (Set.range T) →ₐ[w687479] ℂ := (IntermediateField.val _).comp
    (ht.aevalEquivField.toAlgHom.comp hind.aevalEquivField.symm.toAlgHom)
  obtain ⟨a, ha⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := w687479) (L := IntermediateField.adjoin w687479 (Set.range T)) (M := ℂ) (E := F) f
  refine ⟨a, funext fun i => ?_⟩
  have hTi : T i ∈ IntermediateField.adjoin w687479 (Set.range T) :=
    IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hX : hind.aevalEquivField.symm ⟨T i, hTi⟩ =
      algebraMap (MvPolynomial (Fin g) w687479) (FractionRing (MvPolynomial (Fin g) w687479)) (MvPolynomial.X i) := by
    rw [AlgEquiv.symm_apply_eq]
    ext
    simp
  have := congrArg (fun φ => φ ⟨T i, hTi⟩) ha
  simp only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hX] at this
  exact (by simpa using this :
    AlgHom.domRestrict (IntermediateField.adjoin w687479 (Set.range T)) a ⟨T i, hTi⟩ = t i)

end w102733

theorem w357465 : w997902 → w136300 → w911378 := by
  intro k extend _ F _ _ s v g T B w hT hB hw w573568
  obtain ⟨t, ht⟩ := w102733.w541597 B g
  obtain ⟨a, ha⟩ := w102733.w322776 hT.frame.basis
    (ht.restrictScalars (algebraMap w687479 B).injective)
  have hsep : Algebra.IsSeparable (IntermediateField.adjoin w687479 (Set.range T)) F := by
    have := hT.frame.basis.2
    have : Algebra.IsAlgebraic (IntermediateField.adjoin w687479 (Set.range T)) F :=
      Algebra.IsAlgebraic.of_finite _ _
    infer_instance
  have hdis : w561494.v873174 a B.val := fun n x hx =>
    k.w539467 w687479 F B ℂ a g T hsep (ha ▸ ht) n x hx
  obtain ⟨Φ, _, _, i₁, i₂, w728137⟩ := (k.w802620 F B).1 g T hT.frame.basis
  obtain ⟨l, hl₁, hl₂⟩ := ((k.w802620 F B).2 ℂ a B.val).2.2 Φ i₁ i₂ w728137 hdis
  have hu : v767183 s (w578634 w B.val) := ⟨fun c => by simpa using hw c, fun y => w573568 y y.2⟩
  obtain ⟨w₀, -, hw₁, hw₂, -⟩ := k.w674331 F B Φ i₁ i₂ s g v (w578634 w B.val) w728137 ⟨T, hT⟩ hu
  obtain ⟨w', hw'⟩ := extend Φ (l : Φ →+* ℂ) w₀
  refine ⟨a, w', ha ▸ ht, fun y => ?_, fun y hy => ?_⟩
  · rw [← hl₁, ← hw₁]
    exact hw' (i₁ y)
  · have h := hw' (i₂ ⟨y, hy⟩)
    have h₂ := congrArg (fun u : Valuation B ℝ≥0 => u ⟨y, hy⟩) hw₂
    simp only [AlgHom.coe_toRingHom] at h h₂
    rw [← AlgHom.comp_apply, hl₂] at h
    exact h.trans h₂

end w439130.w611278.v274497
