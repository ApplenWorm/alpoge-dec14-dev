import Mathlib
import R.M27521
import R.M77542
import R.M30696
import R.M00076
import R.M68617
import R.M97060
import R.M27649

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

universe u

structure w248731 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) (s : Fin m) where
  domain : X₁.Opens
  w806573 : domain ≤ π ⁻¹ᵁ U
  w667821 : w624375 (π ≫ p) domain m
  comm : w667821.map ≫ w679471 k m S s = π.resLE U domain w806573 ≫ c.map

private theorem w610602 {X₁ M : Scheme.{u}} (V : X₁.Opens)
    (q : V.toScheme ⟶ M) (W : M.Opens) :
    ∃ (dom : X₁.Opens) (w601097 : dom ≤ V) (g : dom.toScheme ⟶ W.toScheme)
      (r : dom.toScheme ⟶ V.toScheme),
      IsPullback g r W.ι q ∧ r ≫ V.ι = dom.ι ∧
        ∀ y, q.base y ∈ W → V.ι.base y ∈ dom := by
  classical
  have w484462 : Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι) ≤ V := by
    rintro x ⟨y, rfl⟩
    have h1 : V.ι.base ((q ⁻¹ᵁ W).ι.base y) ∈ Set.range V.ι.base := ⟨_, rfl⟩
    rw [Scheme.Opens.range_ι] at h1
    exact h1
  obtain ⟨e, he⟩ : ∃ e : (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).toScheme ≅
      (q ⁻¹ᵁ W).toScheme,
      e.hom ≫ ((q ⁻¹ᵁ W).ι ≫ V.ι) = (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι :=
    ⟨IsOpenImmersion.isoOfRangeEq (Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι)).ι
        ((q ⁻¹ᵁ W).ι ≫ V.ι) (Scheme.Opens.range_ι _),
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _⟩
  refine ⟨Scheme.Hom.opensRange ((q ⁻¹ᵁ W).ι ≫ V.ι), w484462, e.hom ≫ (q ∣_ W),
    e.hom ≫ (q ⁻¹ᵁ W).ι, ?_, ?_, ?_⟩
  · have h1 : IsPullback e.hom (e.hom ≫ (q ⁻¹ᵁ W).ι) ((q ⁻¹ᵁ W).ι) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    have h2 := h1.paste_horiz (isPullback_morphismRestrict q W)
    rwa [Category.id_comp] at h2
  · rw [Category.assoc]
    exact he
  · intro y hy
    exact ⟨⟨y, hy⟩, rfl⟩

private theorem w976880 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) (Z : X.IdealSheafData)
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S) :
    ∃ F : ∀ s : Fin m, s ∈ S → w248731 π c S s,
      (∀ (s : Fin m) (hs : s ∈ S),
          IsPullback (F s hs).w667821.map
            (π.resLE U (F s hs).domain (F s hs).w806573)
            (w679471 k m S s) c.map) ∧
      (∀ x : ↥X₁, x ∈ π ⁻¹ᵁ U → ∃ (s : Fin m) (hs : s ∈ S), x ∈ (F s hs).domain) := by
  classical
  have : AlgebraicGeometry.Etale c.map := c.w790410
  have : AlgebraicGeometry.Flat c.map := inferInstance
  have hcomap : Z.comap U.ι = (w774289 k m S).comap c.map := by
    rw [← w830706, w512847, w624375.w165618]
  have hres : w718279 (π ∣_ U) ((w774289 k m S).comap c.map) := by
    have h1 := hπ.v243971 U
    rwa [hcomap] at h1
  obtain ⟨q, -, hq⟩ := (w350378 k m S).w580605 c.map hres
  have key : ∀ (s : Fin m) (hs : s ∈ S), ∃ B : w248731 π c S s,
      IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map ∧
        ∀ y, q.base y ∈ Scheme.Hom.opensRange (w679210 k m S s hs) →
          (π ⁻¹ᵁ U).ι.base y ∈ B.domain := by
    intro s hs
    obtain ⟨dom, hle, g, r, hpb, w742647, hmem⟩ :=
      w610602 (π ⁻¹ᵁ U) q (Scheme.Hom.opensRange (w679210 k m S s hs))
    have hrange : Set.range (Scheme.Hom.opensRange (w679210 k m S s hs)).ι.base
        = Set.range (w679210 k m S s hs).base :=
      Scheme.Opens.range_ι (Scheme.Hom.opensRange (w679210 k m S s hs))
    obtain ⟨w638097, w706962⟩ : ∃ e : (Scheme.Hom.opensRange (w679210 k m S s hs)).toScheme ≅
        w517865 k m,
        e.hom ≫ w679471 k m S s =
          (Scheme.Hom.opensRange (w679210 k m S s hs)).ι ≫ w960242 k m S := by
      refine ⟨IsOpenImmersion.isoOfRangeEq
          (Scheme.Hom.opensRange (w679210 k m S s hs)).ι
          (w679210 k m S s hs) hrange ≪≫ w491791 k m S s hs, ?_⟩
      have hfac := IsOpenImmersion.isoOfRangeEq_hom_fac
        (Scheme.Hom.opensRange (w679210 k m S s hs)).ι
        (w679210 k m S s hs) hrange
      rw [Iso.trans_hom, Category.assoc, ← w587875,
        ← Category.assoc, hfac]
    have w781817 : w638097.inv ≫ (Scheme.Hom.opensRange (w679210 k m S s hs)).ι ≫
        w960242 k m S = w679471 k m S s := by
      rw [← w706962, Iso.inv_hom_id_assoc]
    have hleft : r ≫ (π ∣_ U) = π.resLE U dom hle := by
      rw [← cancel_mono U.ι, Category.assoc, morphismRestrict_ι, Scheme.Hom.resLE_comp_ι,
        ← Category.assoc, w742647]
    have hsq : IsPullback (g ≫ w638097.hom) (π.resLE U dom hle) (w679471 k m S s) c.map := by
      have h1 : IsPullback (g ≫ w638097.hom) (𝟙 _) w638097.inv g :=
        IsPullback.of_vert_isIso ⟨by simp⟩
      have h2 := h1.paste_vert (hpb.paste_vert hq)
      rwa [Category.id_comp, hleft, w781817] at h2
    have w468319 : AlgebraicGeometry.Etale (g ≫ w638097.hom) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq.flip c.w790410
    refine ⟨⟨dom, hle, ⟨g ≫ w638097.hom, ?_, w468319⟩, hsq.w⟩, hsq, hmem⟩
    calc (g ≫ w638097.hom) ≫ w382548 k m
        = (g ≫ w638097.hom) ≫ w679471 k m S s ≫ w382548 k m := by
          rw [w679703]
      _ = ((g ≫ w638097.hom) ≫ w679471 k m S s) ≫ w382548 k m := by
          simp only [Category.assoc]
      _ = (π.resLE U dom hle ≫ c.map) ≫ w382548 k m := by rw [hsq.w]
      _ = π.resLE U dom hle ≫ c.map ≫ w382548 k m := by simp only [Category.assoc]
      _ = π.resLE U dom hle ≫ U.ι ≫ p := by rw [c.w876678]
      _ = (π.resLE U dom hle ≫ U.ι) ≫ p := by simp only [Category.assoc]
      _ = (dom.ι ≫ π) ≫ p := by rw [Scheme.Hom.resLE_comp_ι]
      _ = dom.ι ≫ π ≫ p := by simp only [Category.assoc]
  choose F w203289 w392273 using key
  refine ⟨F, w203289, ?_⟩
  intro x hx
  have hx' : x ∈ Set.range (π ⁻¹ᵁ U).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hx
  obtain ⟨y, rfl⟩ := hx'
  have hy : q.base y ∈
      (⨆ i : ↥S, Scheme.Hom.opensRange (w679210 k m S i.1 i.2)) := by
    rw [w742995 k m S]
    simp
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact ⟨i.1, i.2, w392273 i.1 i.2 y hi⟩

def w966279 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S)
    (s : Fin m) (hs : s ∈ S) : w248731 π c S s :=
  (w976880 π c S Z hπ w512847).choose s hs

theorem w543789 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S)
    (s : Fin m) (hs : s ∈ S) :
    IsPullback (w966279 π c S hπ w512847 s hs).w667821.map
      (π.resLE U (w966279 π c S hπ w512847 s hs).domain
        (w966279 π c S hπ w512847 s hs).w806573)
      (w679471 k m S s) c.map :=
  (w976880 π c S Z hπ w512847).choose_spec.1 s hs

theorem w286857 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (π : X₁ ⟶ X) {U : X.Opens} {m : ℕ}
    (c : w624375 p U m) (S : Finset (Fin m)) {Z : X.IdealSheafData}
    (hπ : w718279 π Z) (w512847 : w360251 Z U = c.w230504 S)
    (x : ↥X₁) (hx : x ∈ π ⁻¹ᵁ U) :
    ∃ (s : Fin m) (hs : s ∈ S), x ∈ (w966279 π c S hπ w512847 s hs).domain :=
  (w976880 π c S Z hπ w512847).choose_spec.2 x hx

theorem w248731.w360557 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : w248731 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    IsAffine B.domain.toScheme := by
  have : IsAffine (w517865 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (w189502 k m).hom
  exact AlgebraicGeometry.IsAffine.of_isPullback hB

theorem w248731.w758658 {X X₁ : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
    {c : w624375 p U m} {S : Finset (Fin m)} {s : Fin m}
    (B : w248731 π c S s) [IsAffine U.toScheme]
    (hB : IsPullback B.w667821.map (π.resLE U B.domain B.w806573) (w679471 k m S s) c.map) :
    IsPushout (Scheme.Hom.appTop (w679471 k m S s)) (Scheme.Hom.appTop c.map)
      (Scheme.Hom.appTop B.w667821.map)
      (Scheme.Hom.appTop (π.resLE U B.domain B.w806573)) := by
  have : IsAffine (w517865 k m) :=
    AlgebraicGeometry.IsAffine.of_isIso (w189502 k m).hom
  exact AlgebraicGeometry.isPushout_appTop_of_isPullback hB

end w947660

end
