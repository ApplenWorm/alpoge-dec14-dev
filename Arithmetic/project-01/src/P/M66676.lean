import P.M11002

namespace w595962

open w807688 CategoryTheory Limits AlgebraicGeometry MvPolynomial MonoidalCategory CartesianMonoidalCategory
  TensorProduct

variable {K : w870640} {A : w589644 K} {ι : Type} {c : w874488 A.X ι} {O : ValuationSubring K}
  {G : Over (Spec (.of O))} {j : A.X.left ⟶ G.left}

private theorem v883496 {X T Y : Scheme.{0}} [IsReduced T] [Y.IsSeparated] (t : X ⟶ T) [IsDominant t]
    [IsOpenImmersion t] (f : X ⟶ Y) (h : ∀ y ∉ Set.range t, ∃ (U : T.Opens) (g : U.toScheme ⟶ Y), y ∈ U ∧
      pullback.fst U.ι t ≫ g = pullback.snd U.ι t ≫ f) : ∃ d : T ⟶ Y, t ≫ d = f := by
  have w884649 (y : T) : ∃ (Z : Scheme.{0}) (u : Z ⟶ T) (_ : IsOpenImmersion u) (g : Z ⟶ Y), y ∈ Set.range u ∧
      ∀ {W : Scheme.{0}} (a : W ⟶ Z) (b : W ⟶ X), a ≫ u = b ≫ t → a ≫ g = b ≫ f := by
    by_cases hy : y ∈ Set.range t
    · exact ⟨X, t, ‹_›, f, hy, fun a b e => by rw [(cancel_mono t).1 e]⟩
    · obtain ⟨U, g, mem, e⟩ := h y hy
      refine ⟨U, U.ι, inferInstance, g, ⟨⟨y, mem⟩, rfl⟩, fun a b w => ?_⟩
      rw [← pullback.lift_fst a b w, Category.assoc, e, pullback.lift_snd_assoc]
  choose Z u _ g mem agree using w884649
  let C : T.OpenCover := Scheme.Cover.mkOfCovers T Z u fun y => ⟨y, mem y⟩
  obtain ⟨d, glue⟩ : ∃ d : T ⟶ Y, ∀ y, u y ≫ d = g y := ⟨_, C.ι_glueMorphisms g fun (y y' : T) => by
    change pullback.fst (u y) (u y') ≫ g y = pullback.snd (u y) (u y') ≫ g y'
    have := isReduced_of_isOpenImmersion (pullback.fst (u y) (u y') ≫ u y)
    have : IsDominant (pullback.fst (pullback.fst (u y) (u y') ≫ u y) t) :=
      IsZariskiLocalAtTarget.of_isPullback (IsPullback.of_hasPullback _ _).flip ‹_›
    refine ext_of_isDominant (pullback.fst (pullback.fst (u y) (u y') ≫ u y) t) ?_
    rw [← Category.assoc, ← Category.assoc, agree y _ (pullback.snd _ t) ((Category.assoc ..).trans pullback.condition),
      agree y' _ (pullback.snd (pullback.fst (u y) (u y') ≫ u y) t)
        ((Category.assoc ..).trans ((congrArg (_ ≫ ·) pullback.condition.symm).trans pullback.condition))]⟩
  refine ⟨d, Scheme.Cover.hom_ext (C.pullback₁ t) _ _ fun (y : T) => ?_⟩
  change pullback.fst t (u y) ≫ t ≫ _ = pullback.fst t (u y) ≫ f
  rw [pullback.condition_assoc, glue, agree y _ _ pullback.condition.symm]

private theorem w246976 (A : w589644 K) : GeometricallyIntegral (A.X ⊗ A.X).hom := by
  refine ⟨fun k _ y Z a b h => ?_⟩
  have : IsIntegral (pullback A.X.hom y) :=
    pullback_of_geometrically GeometricallyIntegral.geometrically_isIntegral k y
  have : IsLocallyNoetherian (pullback A.X.hom y) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  have w : (a ≫ pullback.fst A.X.hom A.X.hom) ≫ A.X.hom = b ≫ y := (Category.assoc ..).trans h.w
  have square : IsPullback a (pullback.lift _ _ w) (pullback.fst A.X.hom A.X.hom) (pullback.fst A.X.hom y) :=
    .of_bot (by rwa [pullback.lift_snd]) (pullback.lift_fst ..).symm (.of_hasPullback _ _)
  have : GeometricallyIntegral (pullback.lift _ _ w) := MorphismProperty.of_isPullback square inferInstance
  have : Flat (pullback.lift _ _ w) := MorphismProperty.of_isPullback square inferInstance
  have : UniversallyOpen (pullback.lift _ _ w) := MorphismProperty.of_isPullback square inferInstance
  exact GeometricallyIntegral.isIntegral_of_isLocallyNoetherian (pullback.lift _ _ w)

private theorem w215499 (h : IsPullback j A.X.hom G.hom (w756521 O.subtype)) :
    ∃ t : (A.X ⊗ A.X).left ⟶ (G ⊗ G).left, t ≫ (fst G G).left = (fst A.X A.X).left ≫ j ∧
      t ≫ (snd G G).left = (snd A.X A.X).left ≫ j ∧
        IsPullback t (A.X ⊗ A.X).hom (G ⊗ G).hom (w756521 O.subtype) := by
  have w : (pullback.fst A.X.hom A.X.hom ≫ j) ≫ G.hom = (pullback.snd A.X.hom A.X.hom ≫ j) ≫ G.hom := by
    rw [Category.assoc, Category.assoc, h.w, pullback.condition_assoc]
  have square : IsPullback (pullback.lift _ _ w) (pullback.fst A.X.hom A.X.hom) (pullback.fst G.hom G.hom) j :=
    .of_right (by
      rw [pullback.lift_snd, h.w]
      exact (IsPullback.of_hasPullback _ _).flip.paste_horiz h) (pullback.lift_fst ..)
      (IsPullback.of_hasPullback G.hom G.hom).flip
  exact ⟨pullback.lift _ _ w, pullback.lift_fst .., pullback.lift_snd .., square.paste_vert h⟩

open MonObj in
theorem w475692.w736094 [IsDiscreteValuationRing O] (h : w475692 c G j) {π : O.toSubring}
    (law : w079011 c O.toSubring π) : ∃ d, w238733 j d := by
  obtain ⟨t, t₁, t₂, ht⟩ := w215499 h.w630204
  have := h.proper
  have := h.flat
  have := w246976 A
  have : Flat (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : LocallyOfFiniteType (G ⊗ G).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : IsIntegral (A.X ⊗ A.X).left := GeometricallyIntegral.isIntegral_of_subsingleton (A.X ⊗ A.X).hom
  have : G.left.IsSeparated := ⟨by rw [← terminal.comp_from G.hom]; infer_instance⟩
  have := w361609 ht
  obtain ⟨_, _⟩ := w929658 ht
  let f : A.X ⊗ A.X ⟶ A.X := fst A.X A.X / snd A.X A.X
  have base : (f.left ≫ j) ≫ G.hom = t ≫ (G ⊗ G).hom := by rw [Category.assoc, h.w630204.w, Over.w_assoc, ht.w]
  obtain ⟨d, hd⟩ := v883496 t (f.left ≫ j) fun y hy => by
    obtain ⟨F, _, _, _, _, R, _, e, ξ, hR, _, hξ⟩ := w522823 ht hy
    have mem (a) (ha : a ∈ O) : algebraMap K F a ∈ R := (SetLike.ext_iff.1 hR a).2 ha
    let P : w300491 A (algebraMap K F) := Additive.ofMul (ξ ≫ fst A.X A.X)
    let Q : w300491 A (algebraMap K F) := Additive.ofMul (ξ ≫ snd A.X A.X)
    obtain ⟨x, hx, w507285⟩ := (h.points F _ R P mem).1 ⟨Spec.map e.hom ≫ Scheme.fromSpecStalk _ y ≫ (fst G G).left, by
      rw [reassoc_of% hξ, t₁]; exact (Category.assoc ..).symm⟩
    obtain ⟨z, hz, w858857⟩ := (h.points F _ R Q mem).1 ⟨Spec.map e.hom ≫ Scheme.fromSpecStalk _ y ≫ (snd G G).left, by
      rw [reassoc_of% hξ, t₂]; exact (Category.assoc ..).symm⟩
    obtain ⟨q, hq⟩ := (h.points F _ R (P - Q) mem).2 ((law F R hR).sub P Q x z hx hz w507285 w858857)
    replace hq : w756521 R.subtype ≫ q = ξ.left ≫ f.left ≫ j := hq.trans (by
      rw [← Category.assoc, ← Over.comp_left, GrpObj.comp_div]; rfl)
    have : IsDominant (w756521 R.subtype) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2 (by
      rw [CommRingCat.hom_ofHom, (RingHom.injective_iff_ker_eq_bot _).1 R.subtype_injective]; exact bot_le)⟩
    have inverse : Spec.map e.hom ≫ Spec.map e.inv = 𝟙 _ := by rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
    obtain ⟨U, hU, g, hg, -⟩ := spread_out_of_isGermInjective' (G ⊗ G).hom G.hom (x := y) (Spec.map e.inv ≫ q) (by
      rw [← cancel_epi (Spec.map e.hom), Category.assoc, reassoc_of% inverse]
      refine ext_of_isDominant (w756521 R.subtype) ?_
      rw [reassoc_of% hq, reassoc_of% hξ, ← base, Category.assoc])
    refine ⟨U, g, hU, ?_⟩
    have w : (w756521 R.subtype ≫ Spec.map e.hom ≫ U.fromSpecStalkOfMem y hU) ≫ U.ι = ξ.left ≫ t := by
      rw [Category.assoc, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hξ]
    have := isReduced_of_isOpenImmersion (pullback.snd U.ι t)
    have : IsDominant (pullback.lift _ _ w ≫ pullback.snd U.ι t) := by rwa [pullback.lift_snd]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ w) (pullback.snd U.ι t)
    refine ext_of_isDominant (pullback.lift _ _ w) ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.assoc, Category.assoc, ← hg, ← hq,
      reassoc_of% inverse]
  refine ⟨Over.homMk d (ext_of_isDominant t (by rw [← Category.assoc, hd, base])), fun P Q s hP hQ => ?_⟩
  have hs : s = (lift P Q).left ≫ t := pullback.hom_ext
    (hP.trans (by rw [← Over.fst_left, Category.assoc, t₁, ← Category.assoc, ← Over.comp_left, lift_fst]))
    (hQ.trans (by rw [← Over.snd_left, Category.assoc, t₂, ← Category.assoc, ← Over.comp_left, lift_snd]))
  change s ≫ d = _
  rw [hs, Category.assoc, hd, ← Category.assoc, ← Over.comp_left, GrpObj.comp_div, lift_fst, lift_snd]

end w595962
