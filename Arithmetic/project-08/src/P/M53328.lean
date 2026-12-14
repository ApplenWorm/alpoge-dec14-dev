import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w433318

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

variable (R : Type) {K : Type} [CommRing R] [Field K] [Algebra R K] (φ : K)

abbrev w427552 : Spec (.of ↥(v911682 R φ ⊔ v911682 R φ⁻¹)) ⟶ Spec (.of (v911682 R φ)) :=
  spec (Subalgebra.inclusion (le_sup_left (a := v911682 R φ) (b := v911682 R φ⁻¹))).toRingHom

abbrev w953869 : Spec (.of ↥(v911682 R φ ⊔ v911682 R φ⁻¹)) ⟶ Spec (.of (v911682 R φ⁻¹)) :=
  spec (Subalgebra.inclusion (le_sup_right (a := v911682 R φ) (b := v911682 R φ⁻¹))).toRingHom

theorem w842689 (A B : Subalgebra R K) :
    spec (Subalgebra.inclusion (le_sup_left (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R A) =
    spec (Subalgebra.inclusion (le_sup_right (a := A) (b := B))).toRingHom ≫
      spec (algebraMap R B) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl


theorem w068554 : w427552 R φ ≫ spec (algebraMap R (v911682 R φ)) =
    w953869 R φ ≫ spec (algebraMap R (v911682 R φ⁻¹)) :=
  w842689 R _ _

theorem v847804 [IsOpenImmersion (w427552 R φ)] [IsOpenImmersion (w953869 R φ)] : Nonempty (w993481 R φ) := by
  have ha : IsOpenImmersion (pushout.inl (w427552 R φ) (w953869 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (w427552 R φ) (w953869 R φ)) WalkingSpan.left))
  have hb : IsOpenImmersion (pushout.inr (w427552 R φ) (w953869 R φ)) :=
    inferInstanceAs (IsOpenImmersion (colimit.ι (span (w427552 R φ) (w953869 R φ)) WalkingSpan.right))
  refine ⟨{
    X := pushout (w427552 R φ) (w953869 R φ)
    t := pushout.desc (spec (algebraMap R (v911682 R φ))) (spec (algebraMap R (v911682 R φ⁻¹)))
      (w068554 R φ)
    a := pushout.inl (w427552 R φ) (w953869 R φ)
    b := pushout.inr (w427552 R φ) (w953869 R φ)
    w745998 := ha
    w666647 := hb
    cover := ?_
    w375495 := pushout.inl_desc _ _ _
    w771102 := pushout.inr_desc _ _ _
    meet := ?_ }⟩
  · change Set.range (colimit.ι (span (w427552 R φ) (w953869 R φ)) WalkingSpan.left) ∪
      Set.range (colimit.ι (span (w427552 R φ) (w953869 R φ)) WalkingSpan.right) = Set.univ
    refine Set.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, w596062, rfl⟩ :=
      Scheme.IsLocallyDirected.ι_jointly_surjective (span (w427552 R φ) (w953869 R φ)) x
    rcases i with _ | _ | _
    · refine Or.inl ⟨w427552 R φ w596062, ?_⟩
      rw [← Scheme.Hom.comp_apply]
      exact congrArg (fun h ↦ h w596062) (colimit.w (span (w427552 R φ) (w953869 R φ))
        (WidePushoutShape.Hom.init WalkingPair.left))
    · exact Or.inl ⟨w596062, rfl⟩
    · exact Or.inr ⟨w596062, rfl⟩
  · refine IsOpenImmersion.isPullback (w427552 R φ) (w953869 R φ) _ _ pushout.condition.symm ?_
    ext x
    rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
      Scheme.Hom.mem_opensRange, Scheme.Hom.mem_opensRange]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨k, w379032, fj, z, rfl, rfl⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff
        (span (w427552 R φ) (w953869 R φ)) (i := WalkingSpan.left) (j := WalkingSpan.right)).mp hy
      rcases k with _ | _ | _
      · change WidePushoutShape.Hom _ _ at w379032 fj
        cases w379032; cases fj; exact ⟨z, rfl⟩
      · change WidePushoutShape.Hom _ _ at fj
        cases fj
      · change WidePushoutShape.Hom _ _ at w379032
        cases w379032
    · rintro ⟨y, rfl⟩
      refine ⟨w427552 R φ y, ?_⟩
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pushout.condition]

end w433318

theorem w433318 : w171228 := by
  intro w911307 R K _ _ _ φ hφ
  obtain ⟨-, h1, h2⟩ := w911307 R K φ hφ
  open w439130.w285463.w433318 in exact v847804 R φ

end w439130.w285463
