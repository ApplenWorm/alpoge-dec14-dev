import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

open CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct

lemma w126404 {R A B C : Type} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] [Algebra R C] {X : Scheme.{0}} (t : X ⟶ Spec (.of R))
    (f : Spec (.of A) ⟶ X) (g : Spec (.of B) ⟶ X)
    (hf : f ≫ t = spec (algebraMap R A)) (hg : g ≫ t = spec (algebraMap R B))
    (p : A →ₐ[R] C) (q : B →ₐ[R] C) (hpb : IsPullback (spec p.toRingHom) (spec q.toRingHom) f g)
    (hs : Function.Surjective (Algebra.TensorProduct.productMap p q))
    (h : pullback f g ⟶ pullback (f ≫ t) (g ≫ t))
    (h1 : h ≫ pullback.fst _ _ = pullback.fst _ _) (h2 : h ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsClosedImmersion h := by
  let e₁ : pullback (f ≫ t) (g ≫ t) ≅ Spec (.of (A ⊗[R] B)) :=
    pullback.congrHom hf hg ≪≫ pullbackSpecIso R A B
  let e₂ : pullback f g ≅ Spec (.of C) := hpb.isoPullback.symm
  have : IsClosedImmersion (spec (Algebra.TensorProduct.productMap p q).toRingHom) :=
    IsClosedImmersion.spec_of_surjective _ hs
  have key : h = e₂.hom ≫ spec (Algebra.TensorProduct.productMap p q).toRingHom ≫ e₁.inv := by
    apply pullback.hom_ext
    · rw [h1]
      simp only [e₁, e₂, Iso.trans_inv, Iso.symm_hom, Category.assoc, pullback.congrHom_inv,
        pullback.lift_fst, Category.comp_id, pullbackSpecIso_inv_fst]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have e : (Algebra.TensorProduct.productMap p q).toRingHom.comp
          Algebra.TensorProduct.includeLeftRingHom = p.toRingHom := by
        ext x; simp
      rw [e]
      exact hpb.isoPullback_inv_fst.symm
    · rw [h2]
      simp only [e₁, e₂, Iso.trans_inv, Iso.symm_hom, Category.assoc, pullback.congrHom_inv,
        pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      convert hpb.isoPullback_inv_snd.symm using 3
      ext x
      simp
  rw [key]
  infer_instance

lemma w622820 {R K : Type} [CommRing R] [CommRing K] [Algebra R K]
    {A B D : Subalgebra R K} (hA : A ≤ D) (hB : B ≤ D) (hD : D ≤ A ⊔ B) :
    Function.Surjective
      (Algebra.TensorProduct.productMap (Subalgebra.inclusion hA) (Subalgebra.inclusion hB)) := by
  intro z
  have hz : (z : K) ∈ (Algebra.TensorProduct.productMap A.val B.val).range := by
    rw [Algebra.TensorProduct.productMap_range, A.range_val, B.range_val]
    exact hD z.2
  obtain ⟨w, hw⟩ := hz
  refine ⟨w, Subtype.ext ?_⟩
  rw [← hw]
  have e : D.val.comp (Algebra.TensorProduct.productMap (Subalgebra.inclusion hA)
      (Subalgebra.inclusion hB)) = Algebra.TensorProduct.productMap A.val B.val := by
    ext <;> simp
  exact congrArg (fun ψ => ψ w) e

lemma w109429 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {X : Scheme.{0}}
    (f : Spec (.of A) ⟶ X) [Mono f] :
    IsPullback (spec (AlgHom.id R A).toRingHom) (spec (AlgHom.id R A).toRingHom) f f := by
  have e : spec (AlgHom.id R A).toRingHom = 𝟙 _ := by
    simp [spec]
  rw [e]
  exact IsKernelPair.id_of_mono f

lemma w764945 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] :
    Function.Surjective (Algebra.TensorProduct.productMap (AlgHom.id R A) (AlgHom.id R A)) :=
  fun x => ⟨x ⊗ₜ 1, by simp⟩

theorem w913335 : w229024 := by
  intro R K _ _ _ φ G
  have := G.w745998
  have := G.w666647
  let 𝒰 : G.X.OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun | true => Spec (.of (v911682 R φ)) | false => Spec (.of (v911682 R φ⁻¹)))
    (fun | true => G.a | false => G.b) (by
      intro x
      have hx : x ∈ Set.range G.a ∪ Set.range G.b := G.cover ▸ Set.mem_univ x
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩) (by rintro (_ | _) <;> assumption)
  refine ⟨IsZariskiLocalAtTarget.of_openCover
    (Scheme.Pullback.openCoverOfLeftRight 𝒰 𝒰 G.t G.t) ?_⟩
  rintro ⟨i, j⟩
  dsimp [Scheme, Scheme.Cover.pullbackHom]
  refine (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (f := (pullbackDiagonalMapIdIso ..).inv) _).mp ?_
  cases i <;> cases j
  · exact w126404 G.t G.b G.b G.w771102 G.w771102 _ _ (w109429 G.b)
      w764945 _
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_fst ..))
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_snd ..))
  · exact w126404 G.t G.b G.a G.w771102 G.w375495 _ _ G.meet.flip
      (w622820 _ _ (sup_comm _ _).le)
      _ ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_fst ..))
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_snd ..))
  · exact w126404 G.t G.a G.b G.w375495 G.w771102 _ _ G.meet
      (w622820 _ _ le_rfl)
      _ ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_fst ..))
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_snd ..))
  · exact w126404 G.t G.a G.a G.w375495 G.w375495 _ _ (w109429 G.a)
      w764945 _
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_fst ..))
      ((Category.assoc _ _ _).trans (pullbackDiagonalMapIdIso_inv_snd_snd ..))

end w439130.w285463
