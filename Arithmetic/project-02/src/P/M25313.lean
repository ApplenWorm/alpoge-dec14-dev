import P.M53356
import P.M71170

noncomputable section
namespace w439130.v240138.w093160
open w563048.V Polynomial IntermediateField TensorProduct CategoryTheory AlgebraicGeometry w285463 Limits
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → v921748 K L} {d : Derivation K L L} {k : ℕ}
  {A : v420879 Q d k} (S : v506607 A)

theorem w630204 : spec S.X.ι ≫ S.X.X.fromSpecStalk (genericPoint S.X.X) ≫ S.π =
    spec (algebraMap K L) ≫ spec S.T.ι ≫ S.T.X.fromSpecStalk (genericPoint S.T.X) := by
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Scheme.SpecMap_stalkSpecializes_fromSpecStalk
    ((genericPoint_spec S.T.X).specializes (y := S.π (genericPoint S.X.X)) trivial)]
  simp only [← Category.assoc, ← Spec.map_comp]
  congr 2
  ext a
  have := S.compat (genericPoint S.X.X) a
  simpa [RingHom.algebraMap_toAlgebra] using this

theorem w044144 {O : Subring L} {x y : L} (h : w883243 O (x / y)) : w883243 O x ↔ w883243 O y := by
  obtain ⟨x0, w253539⟩ := div_ne_zero_iff.1 h.1
  refine ⟨fun u => ⟨w253539, ?_, ?_⟩, fun u => ⟨x0, ?_, ?_⟩⟩
  · convert mul_mem h.2.2 u.2.1 using 1; field_simp
  · convert mul_mem h.2.1 u.2.2 using 1; field_simp
  · convert mul_mem h.2.1 u.2.1 using 1; field_simp
  · convert mul_mem h.2.2 u.2.2 using 1; field_simp

section
variable {Δ : w194980 K L m} {R : Subring K} {E : Type} [Field E]

theorem w358544 {M : Type} [Field M] [Algebra E M] {P : Set (ValuationSubring M)} (φ : w233111 Δ R Q E P)
    (g : Δ.w767388 R Q d k) {Z T : Scheme.{0}} [Z.IsSeparated] (π : Z ⟶ T) (a : Spec (.of R) ⟶ T) [Mono a]
    (u : ∀ b, Spec (.of (Δ.ring R b)) ⟶ Z) (uo : ∀ b, IsOpenImmersion (u b))
    (w924294 : ∀ b b', spec (Subring.subtype _) ≫ u b = spec (Subring.subtype _) ≫ u b')
    (sq : ∀ b, u b ≫ π = spec (algebraMap _ _) ≫ a) (cover : ∀ y, π y ∈ Set.range a → ∃ b q, u b q = y) :
    ∃ w : ∀ b, Spec (.of (ring φ b)) ⟶ pullback π (spec φ.ψ ≫ a), w310941 _ w ∧
      (∀ b, w b ≫ pullback.fst _ _ = spec (v163401 φ b) ≫ u b) ∧ ∀ b, w b ≫ pullback.snd _ _ = spec (v748064 φ b) := by
  let t := spec φ.ψ ≫ a
  have pb : ∀ b, IsPullback (spec (v748064 φ b)) (spec (v163401 φ b)) t (u b ≫ π) := fun b => by
    rw [sq]
    simpa only [Category.comp_id] using (isPullback_SpecMap_of_isPushout _ _ _ _ (v030655 φ b)).paste_vert
      (.of_vert_isIso_mono (f := a) ⟨(Category.id_comp _).symm⟩)
  have ex : ∀ b, ∃ w : Spec (.of (ring φ b)) ⟶ pullback π t, w ≫ pullback.fst _ _ = spec (v163401 φ b) ≫ u b ∧
      w ≫ pullback.snd _ _ = spec (v748064 φ b) := fun b => ⟨pullback.lift (spec (v163401 φ b) ≫ u b) (spec (v748064 φ b))
        (by rw [Category.assoc, (pb b).w]), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose w w247127 w187560 using ex
  have w857491 : ∀ b, IsPullback (w b) (spec (v163401 φ b)) (pullback.fst π t) (u b) := fun b =>
    .of_right (by rw [w187560]; exact pb b) (w247127 b) (IsPullback.of_hasPullback π t).flip
  obtain ⟨D, i, inj, hi⟩ := v927822 φ g
  have agree : ∀ b b', spec (i b) ≫ u b = spec (i b') ≫ u b' := fun b b' => v849161 _ inj (by
    have : ∀ b, ((RingHom.fst _ _).comp D.subtype).comp (i b) = Subring.subtype _ := fun b =>
      RingHom.ext fun y => congrArg Prod.fst (hi b y)
    rw [← Category.assoc, ← Category.assoc, w595776, w595776, this, this, w924294 b b'])
  have w511153 : w310941 (pullback π t) w := by
    refine ⟨fun b => MorphismProperty.of_isPullback (P := @IsOpenImmersion) (w857491 b).flip (uo b), fun y => ?_,
      fun b b' => pullback.hom_ext ?_ ?_⟩
    · obtain ⟨b, q, hq⟩ := cover (pullback.fst π t y) (by
        rw [← Scheme.Hom.comp_apply, pullback.condition]
        exact ⟨(pullback.snd π t ≫ spec φ.ψ) y, by rw [← Scheme.Hom.comp_apply, Category.assoc]⟩)
      obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback (w857491 b) y q hq.symm
      exact ⟨b, z, hz⟩
    · have : ∀ b, (ring φ b).subtype.comp (v163401 φ b) = ((RingHom.snd _ _).comp D.subtype).comp (i b) := fun b =>
        RingHom.ext fun y => (congrArg Prod.snd (hi b y)).symm
      rw [Category.assoc, Category.assoc, w247127, w247127, ← Category.assoc, ← Category.assoc, w595776, w595776, this, this,
        ← w595776 (i b), ← w595776 (i b'), Category.assoc, Category.assoc, agree b b']
    · rw [Category.assoc, Category.assoc, w187560, w187560, w595776, w595776, w778989, w778989]
  exact ⟨w, w511153, w247127, w187560⟩

theorem w921824 {C : w285463 E} {P : Set (ValuationSubring C.field)} (φ : w233111 Δ R Q E P) (b : Bool)
    (c : Spec (.of (ring φ b)) ⟶ C.X) [IsOpenImmersion c]
    (cg : C.X.fromSpecStalk (genericPoint C.X) = spec (Subring.subtype _) ≫ c) (q : PrimeSpectrum (ring φ b))
    {ch : w289150 K L m} (hch : ch ∈ Δ.w961102 b) (h z : Δ.ring R b) (hh : h.1 = ch.val ch.h) (hz : z.1 = ch.v294300 Q)
    (hr : v163401 φ b h ∉ q.asIdeal) : v163401 φ b z ∈ q.asIdeal ↔ ∃ O ∈ P, O.toSubring = w461946 (c q) := by
  obtain ⟨-, l, hl⟩ := w049560.w878208 E C
  have val := w630571.w438010 _ c (𝟙 _) (by rw [Category.comp_id, cg]) (c q) q rfl _ (hl (c q)).1
  have hx : ∀ y : C.field, y ∈ w163803 (⊤ : Subring E) y := fun y =>
    w832222.2 (isIntegral_algebraMap (x := (⟨y, w551681 rfl⟩ : gen (⊤ : Subring E) {y})))
  have mk := φ.marks b ch hch h z (l (c q)).1 hh hz (l (c q)).2 (val ⟨_, hx _⟩).1
    (le_antisymm ((ValuationSubring.valuation_le_one_iff _ _).2 (val (v163401 φ b h)).1)
      (not_lt.1 fun n => hr ((val (v163401 φ b h)).2.2 n)))
  refine ((val (v163401 φ b z)).2.trans mk).trans ⟨fun o => ⟨_, o, (hl _).1⟩, fun ⟨O, o, e⟩ => ?_⟩
  rwa [ValuationSubring.toSubring_injective ((hl _).1.trans e.symm)]

end

end w093160
open w093160 CategoryTheory AlgebraicGeometry w285463 Limits

theorem w294488 (_ : w738726) : w889172 := by
  intro K L _ _ _ _ _ _ m Q d k A S _ _ j hj E _ _ C P f φ hf
  obtain ⟨hV, hU, hπ⟩ := S.w667821 j hj
  obtain ⟨a, w460306, ar, w412269, -⟩ := w483423 S.T hV
  choose u uo w036286 w924294 w916375 using fun b => w483423 S.X (hU b)
  have := v846831 S.T.b
  have := v846831 S.X.b
  have := v846831 C.hom
  let t := spec φ.ψ ≫ a
  have := v846831 (pullback.snd S.π t)
  have sq : ∀ b, u b ≫ S.π = spec (algebraMap _ _) ≫ a := fun b =>
    v849161 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% w924294, w630204, ← w412269, ← Category.assoc, ← Category.assoc, w595776, w595776]; rfl)
  obtain ⟨w, w511153, w247127, w187560⟩ := w358544 φ (A.good j hj) S.π a u uo (fun b b' => (w924294 b).trans (w924294 b').symm) sq
    fun y h => by
      have : y ∈ S.π ⁻¹ᵁ S.V j := ar.le h
      rw [hπ] at this
      exact this.elim (fun h => ⟨false, (w036286 false).ge h⟩) fun h => ⟨true, (w036286 true).ge h⟩
  obtain ⟨c, hc, cg⟩ := w303449 C φ.x φ.tr
  obtain ⟨e, he⟩ := hc.v939934 w511153
  refine ⟨t, e.hom ≫ pullback.fst _ _, ?_, fun p => ?_⟩
  · have : e.hom ≫ pullback.snd _ _ = C.hom := hc.ext fun b => v849161 (Subring.subtype _) Subtype.val_injective (by
      rw [reassoc_of% he, w187560, ← reassoc_of% cg, w672532.w976286, w595776, w778989])
    exact .of_iso_pullback ⟨by rw [← this, Category.assoc, Category.assoc, pullback.condition]⟩ e rfl this
  obtain ⟨b, q, rfl⟩ := hc.cover p
  have := hc.isOpen b
  have e1 : (e.hom ≫ pullback.fst _ _) (c b q) = u b (PrimeSpectrum.comap (v163401 φ b) q) := by
    rw [← Scheme.Hom.comp_apply, reassoc_of% he, w247127]; rfl
  obtain ⟨ch, hch, h, z, hh, hz, hr, le⟩ := w196662 (A.good j hj) b _ (PrimeSpectrum.comap (v163401 φ b) q).2.ne_top
  have un := hf j hj b ch hch _ (le _ (((hU b).2.2.2 _).1 ((w036286 b).le ⟨_, rfl⟩)) ((w916375 b _ h).2 hr).2.2)
  rw [one_mul] at un
  rw [e1, ← w626910, w044144 (y := ch.v294300 Q) un, ← hz, w916375, not_not]
  exact w921824 φ b (c b) (cg b) q hch h z hh hz hr

end w439130.v240138
