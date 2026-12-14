import P.M24878

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem w067371 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : w947660.w718279 π J) {A A' : Subalgebra k K} (w188998 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) ≫ ι)
    {W : X'.Opens} (w752705 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : w101614 π ι am l W hW) : IsIso (ι' ∣_ W) := by
  obtain ⟨ρ₀, w150613⟩ := w742584 hπ w188998 w513829 u hu l hua hgen ha hι' w752705 hW hC
  have hρ : (w752705.isoSpec.hom ≫ ρ₀) ≫ ι' = W.ι := by
    rw [Category.assoc, w150613, IsAffineOpen.isoSpec_hom_fromSpec]
  have hrange : Set.range (w752705.isoSpec.hom ≫ ρ₀) ⊆ Set.range (ι' ⁻¹ᵁ W).ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    change ι' ((w752705.isoSpec.hom ≫ ρ₀) w) ∈ W
    rw [← Scheme.Hom.comp_apply, hρ]
    exact w.2
  have hs := IsOpenImmersion.lift_fac (ι' ⁻¹ᵁ W).ι _ hrange
  have h1 : IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange ≫ (ι' ∣_ W) = 𝟙 _ := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, reassoc_of% hs, Category.id_comp,
      ← Category.assoc, hρ]
  have hA : ((ι' ∣_ W) ≫ w752705.isoSpec.hom ≫ ρ₀) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) =
      (ι' ⁻¹ᵁ W).ι ≫ Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) := by
    rw [← cancel_mono ι, Category.assoc, Category.assoc, ← hι', Category.assoc,
      reassoc_of% hρ, morphismRestrict_ι_assoc, Category.assoc, hι']
  have hR := congrArg (fun g => (w946463 g).hom) hA
  simp only [w073594, CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hR
  have w713276 : Subalgebra.inclusion w188998 (am l) ≠ 0 := fun h => ha (Subtype.ext
    (by simpa using congrArg Subtype.val h))
  have heq := w944990 w188998 u hu (am l) (fun m => (hua m).symm ▸ (am m).2) hgen
    hR.symm (w184919 (ι' ⁻¹ᵁ W) w713276)
  have h2 : (ι' ∣_ W) ≫ IsOpenImmersion.lift (ι' ⁻¹ᵁ W).ι _ hrange = 𝟙 _ := by
    rw [← cancel_mono (ι' ⁻¹ᵁ W).ι, Category.assoc, hs, Category.id_comp]
    exact w804879 (CommRingCat.hom_ext heq.symm)
  exact ⟨⟨_, h2, h1⟩⟩

theorem w995148 {π : X' ⟶ X} {J : X.IdealSheafData}
    (hπ : w947660.w718279 π J) {A A' : Subalgebra k K} (w188998 : A ≤ A')
    {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (ha : am l ≠ 0) {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) ≫ ι)
    (q : Spec (CommRingCat.of A')) :
    ∃ (W : X'.Opens) (_ : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)),
      w101614 π ι am l W hW ∧ ι' q ∈ W := by
  have hx : ι' q ∈ π ⁻¹ᵁ (ι ''ᵁ ⊤) := by
    change π (ι' q) ∈ ι ''ᵁ ⊤
    rw [← Scheme.Hom.comp_apply, hι', Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  obtain ⟨W₀, f, w272801, w783065, hf, w759487⟩ := w158424 hπ.1 hx
  have w477261 : Ideal.span {f} =
      Ideal.span (Set.range fun m => (w837537 π ι W₀.1 w783065).hom (am m)) := by
    rw [← w759487, w005384 J π ι W₀ w783065, w513829, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨v, w573381⟩ : ∃ v, (w837537 π ι W₀.1 w783065).hom (am l) = v * f := by
    have hmem : (w837537 π ι W₀.1 w783065).hom (am l) ∈ Ideal.span {f} :=
      w477261 ▸ Ideal.subset_span ⟨l, rfl⟩
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    exact ⟨c, hc.symm⟩
  obtain ⟨r, hr⟩ : ∃ r : Fin n → Γ(X', W₀.1),
      ∑ m, r m * (w837537 π ι W₀.1 w783065).hom (am m) = f := by
    have hmem : f ∈ Ideal.span (Set.range fun m => (w837537 π ι W₀.1 w783065).hom (am m)) :=
      w477261 ▸ Ideal.mem_span_singleton_self f
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
    exact ⟨c, hc⟩
  have hq : q ∈ ι' ⁻¹ᵁ W₀.1 := w272801
  have happ := w267372 π ι (Subalgebra.inclusion w188998).toRingHom ι' hι' W₀.1 w783065
  have hβ : ∀ a : A, ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom a) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv (Subalgebra.inclusion w188998 a)) := fun a => by
    have h := congrArg (fun g => g.hom a) happ
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  have : Nonempty (ι' ⁻¹ᵁ W₀.1) := ⟨⟨q, hq⟩⟩
  have hinj : Function.Injective fun y : A' =>
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv y) := by
    have h1 := map_injective_of_isIntegral (X := Spec (CommRingCat.of A'))
      (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤))
    have h2 : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of A')).inv.hom :=
      ((Scheme.ΓSpecIso (CommRingCat.of A')).commRingCatIsoToRingEquiv.symm).injective
    exact h1.comp h2
  have hsplit : ∀ m, ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom (am m)) =
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩) *
      ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom (am l)) := by
    intro m
    rw [hβ, hβ, ← map_mul, ← map_mul]
    congr 2
    exact Subtype.ext (by simp [hua])
  have w713276 : ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom (am l)) ≠ 0 := by
    rw [hβ]
    intro h0
    refine ha (Subtype.ext ?_)
    have h3 : Subalgebra.inclusion w188998 (am l) = 0 := by
      apply hinj
      dsimp only
      rw [h0, map_zero, map_zero]
    simpa using congrArg Subtype.val h3
  have key : ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom (am l)) =
      (ι'.app W₀.1 v * ∑ m, ι'.app W₀.1 (r m) *
        (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W₀.1 ≤ ⊤)).op
          ((Scheme.ΓSpecIso (CommRingCat.of A')).inv ⟨u m, hu m⟩)) *
      ι'.app W₀.1 ((w837537 π ι W₀.1 w783065).hom (am l)) := by
    conv_lhs => rw [w573381, map_mul, ← hr, map_sum]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, hsplit, mul_assoc]
  have hunit : IsUnit (ι'.app W₀.1 v) :=
    IsUnit.of_mul_eq_one _ (mul_right_cancel₀ w713276 (key.symm.trans (one_mul _).symm))
  refine ⟨X'.basicOpen v, W₀.2.basicOpen v, (X'.basicOpen_le v).trans w783065,
    w710841 w513829 W₀ w783065 f hf w759487 l v w573381, ?_⟩
  have hmem : q ∈ ι' ⁻¹ᵁ X'.basicOpen v := by
    rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hunit]
    exact hq
  exact hmem

theorem w699024 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : w947660.w718279 π J)
    {A A' : Subalgebra k K} (w188998 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (w513829 : w140899 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion w188998).toRingHom) ≫ ι) :
    IsOpenImmersion ι' := by
  refine IsZariskiLocalAtTarget.of_range_subset_iSup (P := @IsOpenImmersion)
    (fun W : {W : X'.Opens // IsAffineOpen W ∧
      ∃ hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤), w101614 π ι am l W hW} => W.1) ?_ ?_
  · rintro _ ⟨q, rfl⟩
    obtain ⟨W, w752705, hW, hC, hq⟩ :=
      w995148 hπ w188998 w513829 u hu l hua ha hι' q
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, w752705, hW, hC⟩, hq⟩
  · rintro ⟨W, w752705, hW, hC⟩
    have := w067371 hπ w188998 w513829 u hu l hua hgen ha hι' w752705 hW hC
    infer_instance

end w439130.w772194.w631018
