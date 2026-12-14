import Mathlib
import R.M20593
import R.M21950
import R.M92452
import R.M41228
import R.M27521
import R.M17658
import R.M18840
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

private theorem w357957 {A B : CommRingCat.{u}} (e : A ≅ B) (K : Ideal A) :
    Ideal.map e.inv.hom (Ideal.map e.hom.hom K) = K := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem w718279.v768555 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : w700544 (I.comap g)) :
    ∃ a : W ⟶ X', a ≫ π = g :=
  (h.2 W g hg).exists

noncomputable section

noncomputable def w718279.lift {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : w700544 (I.comap g)) : W ⟶ X' :=
  (h.v768555 g hg).choose

theorem w718279.v687630 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) {W : Scheme.{u}} (g : W ⟶ X)
    (hg : w700544 (I.comap g)) :
    h.lift g hg ≫ π = g :=
  (h.v768555 g hg).choose_spec

end

theorem w718279.v253560 {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) {W : Scheme.{u}} {g : W ⟶ X}
    (hg : w700544 (I.comap g)) {a b : W ⟶ X'}
    (ha : a ≫ π = g) (hb : b ≫ π = g) : a = b :=
  h.v849161 hg ha hb

theorem w718279.w422895 {X X' Y : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) (e : X ≅ Y) :
    w718279 (π ≫ e.hom) (I.comap e.inv) := by
  constructor
  · rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
    exact h.1
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ e.inv) hg
    refine ⟨a, ?_, ?_⟩
    · show a ≫ π ≫ e.hom = g
      rw [← Category.assoc, ha, Category.assoc, e.inv_hom_id, Category.comp_id]
    · intro b hb
      have hb' : b ≫ π ≫ e.hom = g := hb
      refine hu b ?_
      show b ≫ π = g ≫ e.inv
      rw [← hb']
      simp

theorem w718279.v893661 {X X' U : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData}
    (h : w718279 π I) (f : U ⟶ X) [IsOpenImmersion f] :
    w718279 (pullback.snd π f) (I.comap f) := by
  constructor
  · have h1 : (I.comap f).comap (pullback.snd π f)
        = (I.comap π).comap (pullback.fst π f) := by
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
        pullback.condition]
    rw [h1]
    exact h.1.w664295 (pullback.fst π f)
  · intro W g hg
    rw [← Scheme.IdealSheafData.comap_comp] at hg
    obtain ⟨a, ha, hu⟩ := h.2 W (g ≫ f) hg
    refine ⟨pullback.lift a g ha, pullback.lift_snd _ _ _, ?_⟩
    intro b hb
    have hb' : b ≫ pullback.snd π f = g := hb
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst]
      refine hu _ ?_
      show (b ≫ pullback.fst π f) ≫ π = g ≫ f
      rw [Category.assoc, pullback.condition, ← Category.assoc, hb']
    · rw [pullback.lift_snd, hb']

private theorem w569674 (R : Type u) [CommRing R]
    (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec (CommRingCat.of R)), w718279 π I := by
  obtain ⟨J, w513829⟩ : ∃ J : Ideal R, w907316 J = I := by
    refine ⟨Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
      (I.ideal ⟨⊤, isAffineOpen_top _⟩), ?_⟩
    refine Scheme.IdealSheafData.ext_of_isAffine ?_
    rw [w700563, w357957]
  refine ⟨w446770 J, w269420.w198080 J, ?_⟩
  rw [← w513829]
  exact w554761 J

theorem w857648 (R : CommRingCat.{u}) (I : (Spec R).IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ Spec R), w718279 π I :=
  w569674 (R : Type u) I

theorem w060830 (X : Scheme.{u}) [IsAffine X] (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), w718279 π I := by
  obtain ⟨Y, π, hπ⟩ := w857648 Γ(X, ⊤) (I.comap X.isoSpec.inv)
  refine ⟨Y, π ≫ X.isoSpec.inv, ?_⟩
  have h2 := hπ.w422895 X.isoSpec.symm
  simp only [Iso.symm_hom, Iso.symm_inv] at h2
  rwa [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id,
    Scheme.IdealSheafData.comap_id] at h2

private theorem w252935 {A B C : Scheme.{u}} (u : A ⟶ B) (z : B ⟶ C) (p : A) :
    (u ≫ z).base p = z.base (u.base p) := by simp

private theorem w988574 {X : Scheme.{u}} (U : X.Opens) (v : U.toScheme) :
    U.ι.base v ∈ U := by
  have h : U.ι.base v ∈ Set.range ⇑U.ι.base := Set.mem_range_self v
  rwa [Scheme.Opens.range_ι] at h

private theorem w161987 {X P Z : Scheme.{u}} (I : X.IdealSheafData)
    (u : P ⟶ Z) [IsOpenImmersion u] (z : Z ⟶ X) (hz : w700544 (I.comap z)) :
    w700544 (I.comap (u ≫ z)) := by
  rw [Scheme.IdealSheafData.comap_comp]
  exact hz.w664295 u

private theorem w882458 (Z : Scheme.{u}) :
    Set.range ⇑(𝟙 Z : Z ⟶ Z).base = Set.univ := by
  refine Set.eq_univ_of_forall (fun v => ⟨v, ?_⟩)
  simp

private theorem w073609 {Z A B : Scheme.{u}} (a : A ⟶ Z) (b : B ⟶ Z)
    [Mono a] [Mono b] {P : Scheme.{u}} {u v : P ⟶ pullback a b}
    (h : u ≫ pullback.fst a b ≫ a = v ≫ pullback.fst a b ≫ a) : u = v := by
  have h1 : u ≫ pullback.fst a b = v ≫ pullback.fst a b := by
    rw [← cancel_mono a, Category.assoc, Category.assoc]
    exact h
  have h2 : u ≫ pullback.snd a b = v ≫ pullback.snd a b := by
    rw [← cancel_mono b, Category.assoc, Category.assoc, ← pullback.condition]
    exact h
  exact pullback.hom_ext h1 h2

private def w410750 {X : Scheme.{u}} (I : X.IdealSheafData) (S : X.Opens) {Z : Scheme.{u}}
    (z : Z ⟶ X) : Prop :=
  Set.range ⇑z.base ⊆ (S : Set X) ∧ w700544 (I.comap z) ∧
    ∀ {Y : Scheme.{u}} (y : Y ⟶ X), w700544 (I.comap y) →
      Set.range ⇑y.base ⊆ (S : Set X) → ∃! a : Y ⟶ Z, a ≫ z = y

private theorem w445788 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : w410750 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : w700544 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X))
    {a b : Y ⟶ Z} (ha : a ≫ z = y) (hb : b ≫ z = y) : a = b := by
  obtain ⟨c, -, hu⟩ := hz.2.2 y hy hr
  rw [hu a ha, hu b hb]

private noncomputable def w203534 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : w410750 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : w700544 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) : Y ⟶ Z :=
  (hz.2.2 y hy hr).choose

private theorem w592330 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : w410750 I S z) {Y : Scheme.{u}} (y : Y ⟶ X)
    (hy : w700544 (I.comap y)) (hr : Set.range ⇑y.base ⊆ (S : Set X)) :
    w203534 hz y hy hr ≫ z = y :=
  (hz.2.2 y hy hr).choose_spec.1

private theorem w114835 {X Z : Scheme.{u}} {I : X.IdealSheafData} {W : X.Opens}
    {p : Z ⟶ W.toScheme} (h : w718279 p (I.comap W.ι)) : w410750 I W (p ≫ W.ι) := by
  have hrange : Set.range ⇑(W.ι).base = (W : Set X) := W.range_ι
  refine ⟨?_, ?_, ?_⟩
  · rw [← hrange]
    rintro _ ⟨v, rfl⟩
    exact ⟨p.base v, by simp⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro Y y hy w932241
    have hr : Set.range ⇑y.base ⊆ Set.range ⇑W.ι.base := by
      rw [hrange]; exact w932241
    have hfac : IsOpenImmersion.lift W.ι y hr ≫ W.ι = y := IsOpenImmersion.lift_fac W.ι y hr
    have hy2 : w700544 ((I.comap W.ι).comap (IsOpenImmersion.lift W.ι y hr)) := by
      rw [← Scheme.IdealSheafData.comap_comp, hfac]; exact hy
    obtain ⟨a, ha, hu⟩ := h.2 Y (IsOpenImmersion.lift W.ι y hr) hy2
    refine ⟨a, ?_, ?_⟩
    · show a ≫ p ≫ W.ι = y
      rw [← Category.assoc, ha, hfac]
    · intro b hb
      have w917417 : b ≫ (p ≫ W.ι) = y := hb
      refine hu b ?_
      have w460750 : (b ≫ p) ≫ W.ι = IsOpenImmersion.lift W.ι y hr ≫ W.ι := by
        rw [Category.assoc, w917417, hfac]
      exact (cancel_mono W.ι).mp w460750

private theorem w662229 {X Z : Scheme.{u}} {I : X.IdealSheafData} {S : X.Opens}
    {z : Z ⟶ X} (hz : w410750 I S z) (T : X.Opens) :
    w410750 I (S ⊓ T) ((z ⁻¹ᵁ T).ι ≫ z) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    rw [w252935]
    refine TopologicalSpace.Opens.mem_inf.mpr ⟨hz.1 (Set.mem_range_self _), ?_⟩
    exact w988574 (z ⁻¹ᵁ T) p
  · exact w161987 I _ z hz.2.1
  · intro Y y hy hr
    have hrS : Set.range ⇑y.base ⊆ (S : Set X) := fun p hp =>
      (TopologicalSpace.Opens.mem_inf.mp (hr hp)).1
    obtain ⟨a, ha, hu⟩ := hz.2.2 y hy hrS
    have hra : Set.range ⇑a.base ⊆ Set.range ⇑(z ⁻¹ᵁ T).ι.base := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨p, rfl⟩
      show z.base (a.base p) ∈ T
      rw [← w252935, ha]
      exact (TopologicalSpace.Opens.mem_inf.mp (hr (Set.mem_range_self p))).2
    refine ⟨IsOpenImmersion.lift _ a hra, ?_, ?_⟩
    · show IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y
      rw [← Category.assoc, IsOpenImmersion.lift_fac, ha]
    · intro b hb
      have w917417 : b ≫ ((z ⁻¹ᵁ T).ι ≫ z) = y := hb
      have hb' : (b ≫ (z ⁻¹ᵁ T).ι) ≫ z = y := by rw [Category.assoc]; exact w917417
      have h1 : b ≫ (z ⁻¹ᵁ T).ι = a := hu _ hb'
      have h2 : IsOpenImmersion.lift (z ⁻¹ᵁ T).ι a hra ≫ (z ⁻¹ᵁ T).ι = a :=
        IsOpenImmersion.lift_fac _ _ _
      exact (cancel_mono (z ⁻¹ᵁ T).ι).mp (by rw [h1, h2])

private theorem w058962 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ (U : X.Opens).toScheme),
      w718279 p (I.comap (U : X.Opens).ι) := by
  have : IsAffine (U : X.Opens).toScheme := U.2
  exact w060830 _ _

private noncomputable def w099286 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    Scheme.{u} :=
  (w058962 I U).choose

private noncomputable def w305478 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    w099286 I U ⟶ (U : X.Opens).toScheme :=
  (w058962 I U).choose_spec.choose

private theorem w069249 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    w718279 (w305478 I U) (I.comap (U : X.Opens).ι) :=
  (w058962 I U).choose_spec.choose_spec

private noncomputable def w583406 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    w099286 I U ⟶ X :=
  w305478 I U ≫ (U : X.Opens).ι

private theorem w695475 {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens) :
    w410750 I (U : X.Opens) (w583406 I U) :=
  w114835 (w069249 I U)

private noncomputable def w018261 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (w099286 I i).Opens :=
  (w583406 I i) ⁻¹ᵁ (j : X.Opens)

private noncomputable def w554411 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (w018261 I i j).toScheme ⟶ w099286 I i :=
  (w018261 I i j).ι

private theorem w945385 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    w554411 I i j = (w018261 I i j).ι := rfl

private theorem w538503 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : IsOpenImmersion (w554411 I i j) := by
  rw [w945385]
  infer_instance

private noncomputable def w010080 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (w018261 I i j).toScheme ⟶ X :=
  w554411 I i j ≫ w583406 I i

private theorem w599838 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    w010080 I i j = w554411 I i j ≫ w583406 I i := rfl

private theorem w529822 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    w410750 I ((i : X.Opens) ⊓ (j : X.Opens)) (w010080 I i j) :=
  w662229 (w695475 I i) (j : X.Opens)

private theorem w379964 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) (p : (w018261 I i j).toScheme) :
    (w010080 I i j).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) :=
  (w529822 I i j).1 (Set.mem_range_self p)

private theorem w985825 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) :
    Set.range ⇑(w010080 I i j).base ⊆ (((j : X.Opens) ⊓ (i : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (w379964 I i j p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (w379964 I i j p)).1⟩

private noncomputable def w545949 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j : X.affineOpens) : (w018261 I i j).toScheme ⟶ (w018261 I j i).toScheme :=
  w203534 (w529822 I j i) (w010080 I i j)
    (w529822 I i j).2.1 (w985825 I i j)

private theorem w192479 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    w545949 I i j ≫ w010080 I j i = w010080 I i j :=
  w592330 _ _ _ _

private theorem w704593 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsIso (w554411 I i i) := by
  have := w538503 I i i
  have e2 : ((w018261 I i i : (w099286 I i).Opens) : Set (w099286 I i)) = Set.univ := by
    ext v
    simp only [Set.mem_univ, iff_true]
    show (w583406 I i).base v ∈ (i : X.Opens)
    exact (w695475 I i).1 (Set.mem_range_self v)
  have h1 : Set.range ⇑(w554411 I i i).base
      = Set.range ⇑(𝟙 (w099286 I i) : w099286 I i ⟶ w099286 I i).base := by
    rw [w945385, Scheme.Opens.range_ι, e2, w882458]
  have h2 := IsOpenImmersion.isoOfRangeEq_hom_fac (w554411 I i i) (𝟙 (w099286 I i)) h1
  rw [Category.comp_id] at h2
  rw [← h2]
  infer_instance

private theorem w120088 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens) :
    w545949 I i i = 𝟙 ((w018261 I i i).toScheme) := by
  have := w538503 I i i
  rw [← cancel_mono (w554411 I i i)]
  refine w445788 (w695475 I i) (w010080 I i i)
    (w529822 I i i).2.1 ?_ ?_ ?_
  · rintro _ ⟨p, rfl⟩
    exact (TopologicalSpace.Opens.mem_inf.mp (w379964 I i i p)).1
  · rw [Category.assoc, ← w599838, w192479]
  · rw [Category.id_comp, ← w599838]

private noncomputable def w365944 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) : pullback (w554411 I i j) (w554411 I i k) ⟶ X :=
  pullback.fst (w554411 I i j) (w554411 I i k) ≫ w010080 I i j

private theorem w788856 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w365944 I i j k
      = pullback.fst (w554411 I i j) (w554411 I i k) ≫ w010080 I i j := rfl

private theorem w294589 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w700544 (I.comap (w365944 I i j k)) := by
  have := w538503 I i j
  have := w538503 I i k
  have h : w365944 I i j k
      = (pullback.fst (w554411 I i j) (w554411 I i k) ≫ w554411 I i j)
        ≫ w583406 I i := by
    rw [w788856, w599838, Category.assoc]
  rw [h]
  exact w161987 I _ (w583406 I i) (w695475 I i).2.1

private theorem w338683 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (w554411 I i j) (w554411 I i k))) :
    (w365944 I i j k).base p ∈ ((i : X.Opens) ⊓ (j : X.Opens)) := by
  rw [w788856, w252935]
  exact (w529822 I i j).1 (Set.mem_range_self _)

private theorem w800472 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) (p : ↥(pullback (w554411 I i j) (w554411 I i k))) :
    (w365944 I i j k).base p ∈ ((i : X.Opens) ⊓ (k : X.Opens)) := by
  have h : w365944 I i j k
      = pullback.snd (w554411 I i j) (w554411 I i k) ≫ w010080 I i k := by
    rw [w788856, w599838, w599838, ← Category.assoc,
      ← Category.assoc, pullback.condition]
  rw [h, w252935]
  exact (w529822 I i k).1 (Set.mem_range_self _)

private theorem w710949 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(w365944 I i j k).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (w338683 I i j k p)).1

private theorem w832457 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(w365944 I i j k).base ⊆ ((j : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact (TopologicalSpace.Opens.mem_inf.mp (w338683 I i j k p)).2

private theorem w503476 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    Set.range ⇑(w365944 I i j k).base
      ⊆ (((j : X.Opens) ⊓ (k : X.Opens)) : Set X) := by
  rintro _ ⟨p, rfl⟩
  exact TopologicalSpace.Opens.mem_inf.mpr
    ⟨(TopologicalSpace.Opens.mem_inf.mp (w338683 I i j k p)).2,
      (TopologicalSpace.Opens.mem_inf.mp (w800472 I i j k p)).2⟩

private noncomputable def w538299 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (w554411 I i j) (w554411 I i k) ⟶ (w018261 I j k).toScheme :=
  w203534 (w529822 I j k) (w365944 I i j k)
    (w294589 I i j k) (w503476 I i j k)

private theorem w637080 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w538299 I i j k ≫ w010080 I j k = w365944 I i j k :=
  w592330 _ _ _ _

private theorem w274109 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w538299 I i j k ≫ w554411 I j k
      = (pullback.fst (w554411 I i j) (w554411 I i k) ≫ w545949 I i j)
        ≫ w554411 I j i := by
  refine w445788 (w695475 I j) (w365944 I i j k)
    (w294589 I i j k) (w832457 I i j k) ?_ ?_
  · rw [Category.assoc, ← w599838, w637080]
  · rw [Category.assoc, ← w599838, Category.assoc, w192479,
      w788856]

private noncomputable def w598467 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    pullback (w554411 I i j) (w554411 I i k)
      ⟶ pullback (w554411 I j k) (w554411 I j i) :=
  pullback.lift (w538299 I i j k)
    (pullback.fst (w554411 I i j) (w554411 I i k) ≫ w545949 I i j)
    (w274109 I i j k)

private theorem w057269 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w598467 I i j k
      = pullback.lift (w538299 I i j k)
          (pullback.fst (w554411 I i j) (w554411 I i k) ≫ w545949 I i j)
          (w274109 I i j k) := rfl

private theorem w019402 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w598467 I i j k ≫ pullback.snd (w554411 I j k) (w554411 I j i)
      = pullback.fst (w554411 I i j) (w554411 I i k) ≫ w545949 I i j := by
  rw [w057269]
  exact pullback.lift_snd _ _ _

private theorem w731781 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i j k : X.affineOpens) :
    w598467 I i j k ≫ w365944 I j k i
      = w365944 I i j k := by
  rw [w788856, w057269, ← Category.assoc, pullback.lift_fst,
    w637080]

private theorem w315625 {X : Scheme.{u}} (I : X.IdealSheafData) (i j k : X.affineOpens) :
    w598467 I i j k ≫ w598467 I j k i ≫ w598467 I k i j
      = 𝟙 (pullback (w554411 I i j) (w554411 I i k)) := by
  have := w538503 I i j
  have := w538503 I i k
  refine w073609 (w554411 I i j) (w554411 I i k) ?_
  refine w445788 (w695475 I i) (w365944 I i j k)
    (w294589 I i j k) (w710949 I i j k) ?_ ?_
  · simp only [Category.assoc]
    rw [← w599838, ← w788856, w731781,
      w731781, w731781]
  · simp only [Category.id_comp, Category.assoc]
    rw [← w599838, ← w788856]

private noncomputable def w466568 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.GlueData where
  toGlueData :=
    { J := X.affineOpens
      U := fun i => w099286 I i
      V := fun p => (w018261 I p.1 p.2).toScheme
      f := fun i j => w554411 I i j
      f_mono := fun i j => by
        have := w538503 I i j
        infer_instance
      f_hasPullback := fun i j k => by
        have := w538503 I i j
        have := w538503 I i k
        infer_instance
      f_id := fun i => w704593 I i
      t := fun i j => w545949 I i j
      t_id := fun i => w120088 I i
      t' := fun i j k => w598467 I i j k
      t_fac := fun i j k => w019402 I i j k
      cocycle := fun i j k => w315625 I i j k }
  f_open := fun i j => w538503 I i j

private noncomputable def w343700 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (w466568 I).glued

private noncomputable def w304115 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : w099286 I i ⟶ w343700 I :=
  (w466568 I).ι i

private theorem w799596 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : IsOpenImmersion (w304115 I i) :=
  (w466568 I).ι_isOpenImmersion i

private theorem w161833 {X : Scheme.{u}} (I : X.IdealSheafData) (i j : X.affineOpens) :
    w545949 I i j ≫ w554411 I j i ≫ w304115 I j
      = w554411 I i j ≫ w304115 I i :=
  (w466568 I).glue_condition i j

private theorem w331038 {X : Scheme.{u}} (I : X.IdealSheafData)
    (p : w343700 I) :
    ∃ (j : X.affineOpens) (y : w099286 I j), (w304115 I j).base y = p := by
  obtain ⟨j, y, hy⟩ := (w466568 I).ι_jointly_surjective p
  exact ⟨j, y, hy⟩

private theorem w203158 {X : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) :
    pullback.fst (w304115 I x) (w304115 I y) ≫ w583406 I x
      = pullback.snd (w304115 I x) (w304115 I y) ≫ w583406 I y := by
  obtain ⟨m, hm1, w304552⟩ := PullbackCone.IsLimit.lift' ((w466568 I).vPullbackConeIsLimit x y)
    (pullback.fst (w304115 I x) (w304115 I y))
    (pullback.snd (w304115 I x) (w304115 I y)) pullback.condition
  have e1 : m ≫ w554411 I x y = pullback.fst (w304115 I x) (w304115 I y) := hm1
  have e2 : m ≫ (w545949 I x y ≫ w554411 I y x)
      = pullback.snd (w304115 I x) (w304115 I y) := w304552
  have key : w554411 I x y ≫ w583406 I x
      = (w545949 I x y ≫ w554411 I y x) ≫ w583406 I y := by
    rw [Category.assoc]
    exact (w192479 I x y).symm
  have A : pullback.fst (w304115 I x) (w304115 I y) ≫ w583406 I x
      = m ≫ (w554411 I x y ≫ w583406 I x) :=
    (congrArg (fun t => t ≫ w583406 I x) e1).symm.trans
      (Category.assoc m (w554411 I x y) (w583406 I x))
  have B : pullback.snd (w304115 I x) (w304115 I y) ≫ w583406 I y
      = m ≫ ((w545949 I x y ≫ w554411 I y x) ≫ w583406 I y) :=
    (congrArg (fun t => t ≫ w583406 I y) e2).symm.trans
      (Category.assoc m (w545949 I x y ≫ w554411 I y x) (w583406 I y))
  exact A.trans ((congrArg (fun t => m ≫ t) key).trans B.symm)

private noncomputable def w382403 {X : Scheme.{u}} (I : X.IdealSheafData) :
    w343700 I ⟶ X :=
  (w466568 I).openCover.glueMorphisms (fun i => w583406 I i)
    (fun x y => w203158 I x y)

private theorem w495486 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) : w304115 I i ≫ w382403 I = w583406 I i :=
  (w466568 I).openCover.ι_glueMorphisms _ _ i

private theorem w852957 {X : Scheme.{u}} (I : X.IdealSheafData)
    (i : X.affineOpens) (v : w099286 I i) :
    (w382403 I).base ((w304115 I i).base v) = (w583406 I i).base v := by
  rw [← w252935, w495486]

private theorem w104639 {X : Scheme.{u}} (I : X.IdealSheafData) (i : X.affineOpens)
    (p : w343700 I) (hp : (w382403 I).base p ∈ (i : X.Opens)) :
    p ∈ Set.range ⇑(w304115 I i).base := by
  obtain ⟨j, y, hy⟩ := w331038 I p
  have h1 : (w583406 I j).base y ∈ (i : X.Opens) := by
    rw [← w852957 I j y, hy]
    exact hp
  have h2 : y ∈ Set.range ⇑(w554411 I j i).base := by
    rw [w945385, Scheme.Opens.range_ι]
    exact h1
  obtain ⟨v, w573381⟩ := h2
  have hcb : (w545949 I j i ≫ w554411 I i j ≫ w304115 I i).base v
      = (w554411 I j i ≫ w304115 I j).base v := by
    rw [w161833 I j i]
  rw [w252935, w252935, w252935] at hcb
  refine ⟨(w554411 I i j).base ((w545949 I j i).base v), ?_⟩
  rw [hcb, w573381]
  exact hy

private theorem w521339 {X P : Scheme.{u}} (I : X.IdealSheafData)
    (x y : X.affineOpens) (q : P ⟶ X) (hq : w700544 (I.comap q))
    (hx : Set.range ⇑q.base ⊆ ((x : X.Opens) : Set X))
    (hy : Set.range ⇑q.base ⊆ ((y : X.Opens) : Set X))
    {w273546 : P ⟶ w099286 I x} {ay : P ⟶ w099286 I y}
    (hax : w273546 ≫ w583406 I x = q) (hay : ay ≫ w583406 I y = q) :
    w273546 ≫ w304115 I x = ay ≫ w304115 I y := by
  have hxy : Set.range ⇑q.base ⊆ (((x : X.Opens) ⊓ (y : X.Opens)) : Set X) :=
    fun w hw => TopologicalSpace.Opens.mem_inf.mpr ⟨hx hw, hy hw⟩
  have hb1 : w203534 (w529822 I x y) q hq hxy ≫ w010080 I x y = q :=
    w592330 _ _ _ _
  have e1 : w273546 = w203534 (w529822 I x y) q hq hxy ≫ w554411 I x y := by
    refine w445788 (w695475 I x) q hq hx hax ?_
    rw [Category.assoc, ← w599838, hb1]
  have e2 : ay = (w203534 (w529822 I x y) q hq hxy ≫ w545949 I x y)
      ≫ w554411 I y x := by
    refine w445788 (w695475 I y) q hq hy hay ?_
    rw [Category.assoc, ← w599838, Category.assoc, w192479, hb1]
  rw [e1, e2]
  simp only [Category.assoc, ← w161833 I x y]

private noncomputable def w869773 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    W.Opens :=
  g ⁻¹ᵁ (i : X.Opens)

private noncomputable def w858172 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    (w869773 g i).toScheme ⟶ X :=
  (w869773 g i).ι ≫ g

private theorem w026151 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    w858172 g i = (w869773 g i).ι ≫ g := rfl

private theorem w475177 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (i : X.affineOpens) :
    w700544 (I.comap (w858172 g i)) :=
  w161987 I _ g hg

private theorem w514183 {X W : Scheme.{u}} (g : W ⟶ X) (i : X.affineOpens) :
    Set.range ⇑(w858172 g i).base ⊆ ((i : X.Opens) : Set X) := by
  rintro _ ⟨p, rfl⟩
  rw [w026151, w252935]
  exact w988574 (w869773 g i) p

private noncomputable def w360106 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (i : X.affineOpens) :
    (w869773 g i).toScheme ⟶ w099286 I i :=
  w203534 (w695475 I i) (w858172 g i) (w475177 I g hg i)
    (w514183 g i)

private theorem w616292 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (i : X.affineOpens) :
    w360106 I g hg i ≫ w583406 I i = w858172 g i :=
  w592330 _ _ _ _

private noncomputable def w212219 {X W : Scheme.{u}} (g : W ⟶ X) : W.OpenCover :=
  Scheme.Cover.mkOfCovers X.affineOpens (fun i => (w869773 g i).toScheme)
    (fun i => (w869773 g i).ι)
    (fun w => by
      obtain ⟨i, hi⟩ := X.w441420 (g.base w)
      have hw : w ∈ Set.range ⇑(w869773 g i).ι.base := by
        rw [Scheme.Opens.range_ι]
        exact hi
      obtain ⟨v, w573381⟩ := hw
      exact ⟨i, v, w573381⟩)

private theorem w351774 {X W : Scheme.{u}} (g : W ⟶ X) {Z : Scheme.{u}} (a b : W ⟶ Z)
    (h : ∀ i : X.affineOpens, (w869773 g i).ι ≫ a = (w869773 g i).ι ≫ b) : a = b := by
  refine (w212219 g).hom_ext a b (fun i => ?_)
  exact h i

private theorem w415063 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (x y : X.affineOpens) :
    pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ (w360106 I g hg x ≫ w304115 I x)
      = pullback.snd (w869773 g x).ι (w869773 g y).ι
        ≫ (w360106 I g hg y ≫ w304115 I y) := by
  have hxy : pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x
      = pullback.snd (w869773 g x).ι (w869773 g y).ι ≫ w858172 g y := by
    rw [w026151, w026151, ← Category.assoc, ← Category.assoc, pullback.condition]
  have w846563 : w700544 (I.comap
      (pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x)) := by
    have h : pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x
        = (pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ (w869773 g x).ι) ≫ g := by
      rw [w026151, Category.assoc]
    rw [h]
    exact w161987 I _ g hg
  have hrx : Set.range ⇑(pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x).base
      ⊆ ((x : X.Opens) : Set X) := by
    rintro _ ⟨p, rfl⟩
    rw [w252935]
    exact w514183 g x (Set.mem_range_self _)
  have w932241 : Set.range ⇑(pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x).base
      ⊆ ((y : X.Opens) : Set X) := by
    rw [hxy]
    rintro _ ⟨p, rfl⟩
    rw [w252935]
    exact w514183 g y (Set.mem_range_self _)
  rw [← Category.assoc, ← Category.assoc]
  refine w521339 I x y
    (pullback.fst (w869773 g x).ι (w869773 g y).ι ≫ w858172 g x) w846563 hrx w932241 ?_ ?_
  · rw [Category.assoc, w616292]
  · rw [Category.assoc, w616292, hxy]

private noncomputable def w986267 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) : W ⟶ w343700 I :=
  (w212219 g).glueMorphisms (fun i => w360106 I g hg i ≫ w304115 I i)
    (fun x y => w415063 I g hg x y)

private theorem w059287 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (i : X.affineOpens) :
    (w869773 g i).ι ≫ w986267 I g hg = w360106 I g hg i ≫ w304115 I i :=
  (w212219 g).ι_glueMorphisms _ _ i

private theorem w665711 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) : w986267 I g hg ≫ w382403 I = g := by
  refine w351774 g (w986267 I g hg ≫ w382403 I) g (fun i => ?_)
  rw [← Category.assoc, w059287, Category.assoc, w495486, w616292,
    w026151]

private theorem w251300 {X W : Scheme.{u}} (I : X.IdealSheafData) (g : W ⟶ X)
    (hg : w700544 (I.comap g)) (b : W ⟶ w343700 I)
    (hb : b ≫ w382403 I = g) : b = w986267 I g hg := by
  refine w351774 g b (w986267 I g hg) (fun i => ?_)
  rw [w059287]
  have hr : Set.range ⇑((w869773 g i).ι ≫ b).base ⊆ Set.range ⇑(w304115 I i).base := by
    rintro _ ⟨p, rfl⟩
    refine w104639 I i _ ?_
    rw [← w252935, Category.assoc, hb]
    exact w514183 g i (Set.mem_range_self p)
  have := w799596 I i
  have hc : IsOpenImmersion.lift (w304115 I i) ((w869773 g i).ι ≫ b) hr ≫ w304115 I i
      = (w869773 g i).ι ≫ b := IsOpenImmersion.lift_fac _ _ _
  have w009678 : IsOpenImmersion.lift (w304115 I i) ((w869773 g i).ι ≫ b) hr ≫ w583406 I i
      = w858172 g i := by
    rw [← w495486 I i, ← Category.assoc, hc, Category.assoc, hb, w026151]
  have hc3 : IsOpenImmersion.lift (w304115 I i) ((w869773 g i).ι ≫ b) hr
      = w360106 I g hg i :=
    w445788 (w695475 I i) (w858172 g i) (w475177 I g hg i)
      (w514183 g i) w009678 (w616292 I g hg i)
  rw [← hc, hc3]

private theorem w162375 {X : Scheme.{u}} (I : X.IdealSheafData) :
    w718279 (w382403 I) I := by
  constructor
  · have : ∀ i : X.affineOpens, IsOpenImmersion (w304115 I i) := fun i =>
      w799596 I i
    refine w700544.w834624 (I.comap (w382403 I))
      (fun i => w099286 I i) (fun i => w304115 I i) ?_ ?_
    · intro p
      obtain ⟨j, y, hy⟩ := w331038 I p
      exact ⟨j, y, hy⟩
    · intro i
      rw [← Scheme.IdealSheafData.comap_comp, w495486]
      exact (w695475 I i).2.1
  · intro W g hg
    exact ⟨w986267 I g hg, w665711 I g hg,
      fun b hb => w251300 I g hg b hb⟩

theorem w892372 (X : Scheme.{u}) (I : X.IdealSheafData) :
    ∃ (Y : Scheme.{u}) (π : Y ⟶ X), w718279 π I :=
  ⟨w343700 I, w382403 I, w162375 I⟩

noncomputable section

noncomputable def w686946 {X : Scheme.{u}} (I : X.IdealSheafData) : Scheme.{u} :=
  (w892372 X I).choose

noncomputable def w686946.proj {X : Scheme.{u}} (I : X.IdealSheafData) : w686946 I ⟶ X :=
  (w892372 X I).choose_spec.choose

end

theorem w686946.w200027 {X : Scheme.{u}} (I : X.IdealSheafData) :
    w718279 (w686946.proj I) I :=
  (w892372 X I).choose_spec.choose_spec

end w947660
