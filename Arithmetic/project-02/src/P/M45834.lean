import P.M58238

noncomputable section

namespace w439130.w285463.v861911



theorem w626913 : w534190 := by
  open AlgebraicGeometry CategoryTheory Limits in
  intro _ hSI hCS w862524 Φ E _ t ht
  let V : Φ.T.Opens := ⟨{τ | Φ.w978773 τ}, (hCS Φ).2.1⟩
  have : SmoothOfRelativeDimension 1 (Φ.π ∣_ V) := w862524 Φ V (fun τ h => h)
  have hr : Set.range t ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    have hx : x = IsLocalRing.closedPoint E := Subsingleton.elim _ _
    subst hx
    exact ht
  let t' := IsOpenImmersion.lift V.ι t hr
  have ht' : t' ≫ V.ι = t := IsOpenImmersion.lift_fac _ _ _
  have : SmoothOfRelativeDimension 1 (pullback.snd (Φ.π ∣_ V) t') :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1)
      (IsPullback.of_hasPullback (Φ.π ∣_ V) t') ‹_›
  have : GeometricallyIntegral (pullback.snd (Φ.π ∣_ V) t') := hSI _ _ _
  have hP : IsPullback (pullback.fst (Φ.π ∣_ V) t' ≫ (Φ.π ⁻¹ᵁ V).ι)
      (pullback.snd (Φ.π ∣_ V) t') Φ.π t := by
    have h := (IsPullback.of_hasPullback (Φ.π ∣_ V) t').paste_horiz
      (isPullback_morphismRestrict Φ.π V).flip
    rwa [ht'] at h
  exact ⟨w919280.w233111.mk (w285463.mk (pullback (Φ.π ∣_ V) t') (pullback.snd _ _))
    t _ hP, rfl⟩

end w439130.w285463.v861911
