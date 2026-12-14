import P.M64048

noncomputable section
namespace w439130.v240138.w093160
open w563048.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry w285463 Limits
open scoped Classical

theorem w595776 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    spec g ≫ spec f = spec (g.comp f) := (Spec.map_comp _ _).symm

theorem w354250 {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (h : Function.Injective f) :
    IsDominant (spec f) := ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).2
      (by rw [(RingHom.injective_iff_ker_eq_bot f).1 h]; exact bot_le)⟩

theorem v849161 {A M : Type} [CommRing A] [Field M] (j : A →+* M) (h : Function.Injective j) {Z : Scheme.{0}}
    [Z.IsSeparated] {f g : Spec (.of A) ⟶ Z} (e : spec j ≫ f = spec j ≫ g) : f = g := by
  have := w354250 j h
  have : IsDomain (CommRingCat.of A) := h.isDomain j
  exact ext_of_isDominant (spec j) e

theorem v846831 {X : Scheme.{0}} {A : CommRingCat.{0}} (t : X ⟶ Spec A) [IsSeparated t] : X.IsSeparated :=
  ⟨by rw [← terminal.comp_from t]; infer_instance⟩

theorem w609868 {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) : IsIso (spec e.toRingHom) := by
  have : IsIso (CommRingCat.ofHom e.toRingHom) := e.toCommRingCatIso.isIso_hom
  infer_instance

theorem w867373 {A F : Type} [CommRing A] [Field F] (j : A →+* F) (h : Function.Injective j) (S : Subring F)
    (hS : Set.range j = S) : ∃ e : A ≃+* S, S.subtype.comp e.toRingHom = j := by
  have m : ∀ a, j a ∈ S := fun a => by rw [← SetLike.mem_coe, ← hS]; exact ⟨a, rfl⟩
  refine ⟨.ofBijective (j.codRestrict S m) ⟨fun a b e => h (congrArg Subtype.val e), fun s => ?_⟩, rfl⟩
  obtain ⟨a, e⟩ : s.1 ∈ Set.range j := hS ▸ s.2
  exact ⟨a, Subtype.ext e⟩

variable {M ι : Type} [Field M] {A : ι → Subring M}

structure w310941 (Y : Scheme.{0}) (w : ∀ b, Spec (.of (A b)) ⟶ Y) : Prop where
  isOpen : ∀ b, IsOpenImmersion (w b)
  cover : ∀ y, ∃ b q, w b q = y
  agree : ∀ b b', spec (A b).subtype ≫ w b = spec (A b').subtype ≫ w b'

theorem w310941.v569708 {Y Z : Scheme.{0}} [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : w310941 Y w)
    (g : ∀ b, Spec (.of (A b)) ⟶ Z) (e : ∀ b b', spec (A b).subtype ≫ g b = spec (A b').subtype ≫ g b') :
    ∃ f : Y ⟶ Z, ∀ b, w b ≫ f = g b := by
  have := h.isOpen
  let 𝒰 : Y.OpenCover := Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen
  have H : ∀ b b', pullback.fst (w b) (w b') ≫ g b = pullback.snd _ _ ≫ g b' := fun b b' => by
    let l : Spec (.of M) ⟶ pullback (w b) (w b') := pullback.lift _ _ (h.agree b b')
    have : IsDominant (l ≫ pullback.fst (w b) (w b')) := by
      rw [pullback.lift_fst]; exact w354250 _ Subtype.val_injective
    have := IsDominant.of_comp_of_isOpenImmersion l (pullback.fst (w b) (w b'))
    have := isReduced_of_isOpenImmersion (pullback.fst (w b) (w b'))
    refine ext_of_isDominant l ?_
    rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, e b b']
  exact ⟨𝒰.glueMorphisms g H, fun b => 𝒰.ι_glueMorphisms g H b⟩

theorem w310941.ext {Y Z : Scheme.{0}} {w : ∀ b, Spec (.of (A b)) ⟶ Y} (h : w310941 Y w) {f g : Y ⟶ Z}
    (e : ∀ b, w b ≫ f = w b ≫ g) : f = g :=
  Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers ι _ w h.cover h.isOpen : Y.OpenCover) f g e

theorem w310941.v939934 {Y Z : Scheme.{0}} [Y.IsSeparated] [Z.IsSeparated] {w : ∀ b, Spec (.of (A b)) ⟶ Y}
    {w' : ∀ b, Spec (.of (A b)) ⟶ Z} (h : w310941 Y w) (h' : w310941 Z w') : ∃ e : Y ≅ Z, ∀ b, w b ≫ e.hom = w' b := by
  obtain ⟨f, hf⟩ := h.v569708 w' h'.agree
  obtain ⟨g, hg⟩ := h'.v569708 w h.agree
  exact ⟨⟨f, g, h.ext fun b => by rw [reassoc_of% hf, hg, Category.comp_id],
    h'.ext fun b => by rw [reassoc_of% hg, hf, Category.comp_id]⟩, hf⟩

theorem w553629 {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (s : Set M) :
    gen (⊤ : Subring E) s = (Algebra.adjoin R s).toSubring := by
  rw [Algebra.adjoin_eq_ring_closure, h, gen, Subring.coe_top, Set.image_univ]

theorem w230958 {E R : Type} [Field E] [Algebra E M] [CommRing R] [Algebra R M]
    (h : Set.range (algebraMap R M) = Set.range (algebraMap E M)) (x y : M) :
    y ∈ w163803 (⊤ : Subring E) x ↔ y ∈ v911682 R x := by
  rw [w832222, w553629 h]; rfl

theorem w303449 {E : Type} [Field E] [CharZero E] (C : w285463 E) (x : C.field) (hx : Transcendental E x) :
    ∃ w : ∀ b : Bool, Spec (.of (w163803 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X, w310941 C.X w ∧
      ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w b := by
  obtain ⟨G⟩ := w049560.w113344 (⊤ : ValuationSubring E) C.field x hx.ne_zero
  obtain ⟨i, hi, ha⟩ := w672532 w049560.tow625153 E C ⊤ x G hx
  have hb := ha.trans (w630571.w232607 G)
  have : IsIso (spec (⊤ : ValuationSubring E).subtype) := w609868 (.ofBijective (⊤ : ValuationSubring E).subtype
    ⟨Subtype.val_injective, fun a => ⟨⟨a, trivial⟩, rfl⟩⟩)
  have : IsIso i := hi.isIso_fst_of_isIso
  have hr : Set.range (algebraMap (⊤ : ValuationSubring E) C.field) = Set.range (algebraMap E C.field) :=
    Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨a, e⟩, fun ⟨a, e⟩ => ⟨⟨a, trivial⟩, e⟩⟩
  have key : ∀ (φ : C.field) (a : Spec (.of (v911682 (⊤ : ValuationSubring E) φ)) ⟶ G.X), IsOpenImmersion a →
      C.X.fromSpecStalk (genericPoint C.X) ≫ i = spec (v911682 _ φ).val.toRingHom ≫ a →
      ∃ w : Spec (.of (w163803 (⊤ : Subring E) φ)) ⟶ C.X, IsOpenImmersion w ∧ (∀ y, i y ∈ Set.range a → ∃ q, w q = y) ∧
        C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ w := fun φ a _ h => by
    obtain ⟨e, he⟩ := w867373 (v911682 (⊤ : ValuationSubring E) φ).val.toRingHom Subtype.val_injective
      (w163803 (⊤ : Subring E) φ) (Set.ext fun y => ⟨fun ⟨z, e⟩ => (w230958 hr φ y).2 (e ▸ z.2),
        fun m => ⟨⟨y, (w230958 hr φ y).1 m⟩, rfl⟩⟩)
    have := w609868 e
    refine ⟨spec e.toRingHom ≫ a ≫ inv i, inferInstance, fun y ⟨q, hq⟩ => ?_, ?_⟩
    · obtain ⟨q', rfl⟩ := (spec e.toRingHom).surjective q
      refine ⟨q', i.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← hq]; rfl
    · rw [← Category.assoc, w595776, he, ← reassoc_of% h, IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨w, o, c, g⟩ := key x G.a G.w745998 ha
  obtain ⟨w', o', c', g'⟩ := key x⁻¹ G.b G.w666647 hb
  let v : ∀ b : Bool, Spec (.of (w163803 (⊤ : Subring E) (if b then x⁻¹ else x))) ⟶ C.X := fun b => Bool.rec w w' b
  have hg : ∀ b, C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ v b := fun b => Bool.rec g g' b
  refine ⟨v, ⟨fun b => Bool.rec o o' b, fun y => ?_, fun b b' => (hg b).symm.trans (hg b')⟩, hg⟩
  rcases (G.cover ▸ Set.mem_univ (i y) : i y ∈ Set.range G.a ∪ Set.range G.b) with h | h
  · exact ⟨false, c y h⟩
  · exact ⟨true, c' y h⟩

theorem w626910 {F : Type} [Field F] (V : w667230 F) (y : V.X) (g : V.X.functionField) :
    w883243 (V.v129527 y) (V.ι g) ↔ w784698 y g := by
  have m : ∀ g, V.ι g ∈ V.v129527 y ↔ g ∈ w461946 y := fun g =>
    ⟨fun ⟨g', h, e⟩ => V.ι.injective e ▸ h, fun h => ⟨g, h, rfl⟩⟩
  rw [w883243, w784698, ← map_inv₀, m, m, _root_.map_ne_zero]

theorem w483423 {F : Type} [Field F] (V : w667230 F) {U : V.X.Opens} {B : Subring F} (h : V.w449565 U B) :
    ∃ u : Spec (.of B) ⟶ V.X, IsOpenImmersion u ∧ Set.range u = U ∧
      spec B.subtype ≫ u = spec V.ι ≫ V.X.fromSpecStalk (genericPoint V.X) ∧
        ∀ (q : PrimeSpectrum B) (a : B), w883243 (V.v129527 (u q)) a.1 ↔ a ∉ q.asIdeal := by
  obtain ⟨hU, hg, hB, -⟩ := h
  obtain ⟨e, he⟩ := w867373 (V.ι.comp (V.X.presheaf.germ U _ hg).hom)
    (V.ι.injective.comp (germ_injective_of_isIntegral V.X _ hg)) B (by
      rw [← hB]; exact Set.ext fun y => ⟨fun ⟨a, e⟩ => ⟨_, ⟨hg, a, rfl⟩, e⟩, fun ⟨_, ⟨_, a, rfl⟩, e⟩ => ⟨a, e⟩⟩)
  have := w609868 e
  have hr : Set.range (spec e.toRingHom ≫ hU.fromSpec) = U := by
    rw [← hU.range_fromSpec, Scheme.Hom.comp_base, TopCat.coe_comp]
    exact (spec e.toRingHom).surjective.range_comp _
  refine ⟨spec e.toRingHom ≫ hU.fromSpec, inferInstance, hr, ?_, fun q a => ?_⟩
  · rw [← Category.assoc, w595776, he, ← hU.fromSpecStalk_eq_fromSpecStalk hg, IsAffineOpen.fromSpecStalk,
      ← w595776, Category.assoc]; rfl
  · obtain ⟨s, rfl⟩ := e.surjective a
    have e1 : (e s).1 = V.ι (V.X.presheaf.germ U _ hg s) := RingHom.congr_fun he s
    rw [e1, w626910, (((v296206.w519636 v861911.w652370 w049560).w546907 V.X).2.2 U hg s _
      (by rw [← SetLike.mem_coe, ← hr]; exact ⟨q, rfl⟩)).2]
    change spec e.toRingHom q ∈ hU.fromSpec ⁻¹ᵁ V.X.basicOpen s ↔ _
    rw [hU.fromSpec_preimage_basicOpen]; rfl

end w439130.v240138.w093160
