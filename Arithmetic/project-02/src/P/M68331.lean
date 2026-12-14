import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w018274

theorem w121379 {R K : Type} [CommRing R] [Field K] [Algebra R K] {𝒜 : Set (Subalgebra R K × K)}
    {S T : Set (ValuationSubring K)} (h : w733139 𝒜 T) (hST : S ⊆ T) : w733139 𝒜 S := by
  intro c hc
  obtain ⟨J, w513829, hu⟩ := h c hc
  exact ⟨J, fun f hf P hP w860387 => w513829 f hf P (hST hP) w860387, hu⟩

theorem w630540 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (O : ValuationSubring F)
    (hO : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  have w555954 : O = (w.maximalIdeal.valuation F).valuationSubring := by
    ext a
    rw [hO, Valuation.mem_valuationSubring_iff, ← w.norm_embedding_eq,
      NumberField.FinitePlace.norm_embedding',
      ← NNReal.coe_one, NNReal.coe_le_coe,
      WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]
  subst w555954
  show IsDiscreteValuationRing (w.maximalIdeal.valuation F).integer
  infer_instance

end w018274

theorem w018274 : w101638 := by
  intro b w632000 w684590 w093127 ta F _ _ P w O j hO hj w926297
  have := w018274.w630540 w O hO
  obtain ⟨𝒳, Z, t, i, z, w387345, w031074, hpb, hci, het, hpre⟩ := w926297
  obtain ⟨hint, e, he, hloc⟩ := w093127 F P.C O 𝒳 t i w387345 hpb
  have := b.w514812 F P.C O 𝒳 t i w387345 hpb
  obtain ⟨𝒜, w737373, w123776⟩ := ta O P.C.field 𝒳 Z t z e (fun a => by rw [he a]; rfl)
  obtain ⟨-, -, hgen, w188036, w971338⟩ := b.words' F P.C
  obtain ⟨eL, w842380⟩ := (b.w878208 F P.C).2
  have w633072 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = w461946 y →
      W = (eL y).1 :=
    fun y W hW => ValuationSubring.toSubring_injective (hW.trans (w842380 y).1.symm)
  have hinj : ∀ y y' : P.C.X, w461946 y = w461946 y' → y = y' := by
    intro y y' h
    apply eL.injective
    exact Subtype.ext (ValuationSubring.toSubring_injective
      ((w842380 y).1.trans (h.trans (w842380 y').1.symm)))
  refine w632000 F P.C.field P.C.w236986 w O j hO hgen hj.1 𝒜 (w188036 P.x).1 (v101491 (P.Δ : Set P.C.X)) w737373
    (fun f => (hj.2 f).trans (by rw [← w971338 P.x]; exact Iff.rfl)) ?_ ?_ ?_ ?_
  · refine Set.Finite.subset (P.Δ.finite_toSet.biUnion
      (t := fun y => {W : ValuationSubring P.C.field | W.toSubring = w461946 y})
      fun y _ => Set.Subsingleton.finite fun W₁ h₁ W₂ h₂ =>
        ValuationSubring.toSubring_injective (h₁.trans h₂.symm)) ?_
    rintro W ⟨y, hy, hW⟩
    exact Set.mem_biUnion hy hW
  · rintro ⟨y, hy, hW⟩
    have := hinj _ _ ((w971338 P.x).symm.trans hW)
    exact P.off (this ▸ hy)
  · rintro W ⟨y, hy, hW⟩
    refine ⟨?_, ((w684590 F P.C y W hW).2.1).1 (P.closed y hy)⟩
    rw [w633072 y W hW]
    exact (eL y).2
  · refine w018274.w121379 w123776 ?_
    have key : ∀ y ∈ (insert P.x.v903378 (P.Δ : Set P.C.X)), ∀ W : ValuationSubring P.C.field,
        W.toSubring = w461946 y →
          ∃ y' ∈ Set.range z, (W : Set P.C.field) = e '' w461946 y' := by
      intro y hy W hW
      have hy' : y ∈ i ⁻¹' Set.range z := by rw [hpre]; simpa using hy
      refine ⟨i y, hy', ?_⟩
      rw [hloc y, ← hW]
      rfl
    rintro W hW
    rcases hW with rfl | ⟨y, hy, hW⟩
    · exact key P.x.v903378 (Set.mem_insert _ _) _ (w971338 P.x)
    · exact key y (Set.mem_insert_of_mem _ hy) W hW

end w439130.w285463
