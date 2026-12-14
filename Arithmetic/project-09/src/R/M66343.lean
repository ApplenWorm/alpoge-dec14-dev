import Mathlib
import R.M92452
import R.M25534
import R.M86799
import R.M86160
import R.M67315
import R.M88175
import R.M73645
import R.M97060
import R.M33473
import R.M17658
import R.M18840
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

section w206673

variable {k K : Type u} [Field k] [Field K] {φ : CommRingCat.of k ⟶ CommRingCat.of K}
  {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of K)}
  {f : Y ⟶ X}

theorem w741549 (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.IsAffineHom f := by
  have hφ : AlgebraicGeometry.IsAffineHom (Spec.map φ) := inferInstance
  exact MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsAffineHom) hsq hφ

theorem w702778 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) :
    AlgebraicGeometry.Smooth q := by
  have hp : AlgebraicGeometry.Smooth p := inferInstance
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @AlgebraicGeometry.Smooth)
    hsq.flip hp

def w526832 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : w624375 p U m) :
    ULift.{u} (Fin m) → Γ(↑(g ⁻¹ᵁ U), ⊤) :=
  fun i => (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.v724479 i.down))

theorem w485752 (g : Y ⟶ X) {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (i : ULift.{u} (Fin m)) :
    w526832 g c i =
      (g ⁻¹ᵁ U).topIso.inv.hom ((g.appLE U (g ⁻¹ᵁ U) le_rfl).hom (c.v724479 i.down)) :=
  rfl

private theorem w482666 {Z : Scheme.{u}} {A : (Z.Opens)ᵒᵖ} (g : A ⟶ A) :
    Z.presheaf.map g = 𝟙 _ := by
  obtain rfl : g = 𝟙 A := Subsingleton.elim g (𝟙 A)
  exact Z.presheaf.map_id A

private theorem w554961 {Z W : Scheme.{u}} (g : Z ⟶ W)
    (e : (⊤ : Z.Opens) ≤ g ⁻¹ᵁ ⊤) : g.appLE ⊤ ⊤ e = g.appTop := by
  have h1 : Z.presheaf.map (homOfLE e).op = 𝟙 Γ(Z, ⊤) := w482666 _
  calc g.appLE ⊤ ⊤ e = g.app ⊤ ≫ Z.presheaf.map (homOfLE e).op := rfl
    _ = g.appTop := by rw [h1]; exact Category.comp_id _

private theorem w717018 {Z : Scheme.{u}} (A : Z.Opens)
    (e : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A) : A.ι.appLE A ⊤ e = A.topIso.inv := by
  simp
  exact AlgebraicGeometry.Scheme.w870747 _ _ _

private theorem w852221 {X₁ X₂ X₃ : Scheme.{u}} (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃)
    {A : X₃.Opens} {B : X₂.Opens} {C : X₁.Opens} (e₁ : B ≤ b ⁻¹ᵁ A) (e₂ : C ≤ a ⁻¹ᵁ B)
    (e₃ : C ≤ (a ≫ b) ⁻¹ᵁ A) :
    b.appLE A B e₁ ≫ a.appLE B C e₂ = (a ≫ b).appLE A C e₃ := by
  rw [Scheme.Hom.appLE_comp_appLE]

private theorem w527298 {Z W : Scheme.{u}} (g : Z ⟶ W) {A : W.Opens}
    {B : Z.Opens} (e : B ≤ g ⁻¹ᵁ A) (r : B.toScheme ⟶ A.toScheme) (hr : r ≫ A.ι = B.ι ≫ g)
    (x : Γ(W, A)) :
    r.appTop.hom (A.topIso.inv.hom x) = B.topIso.inv.hom ((g.appLE A B e).hom x) := by
  have eA : (⊤ : A.toScheme.Opens) ≤ A.ι ⁻¹ᵁ A := by intro z _; exact z.2
  have eB : (⊤ : B.toScheme.Opens) ≤ B.ι ⁻¹ᵁ B := by intro z _; exact z.2
  have w355750 : (⊤ : B.toScheme.Opens) ≤ r ⁻¹ᵁ (⊤ : A.toScheme.Opens) := by simp
  have w033666 : (⊤ : B.toScheme.Opens) ≤ (B.ι ≫ g) ⁻¹ᵁ A := by intro z _; exact e z.2
  have w694113 : (⊤ : B.toScheme.Opens) ≤ (r ≫ A.ι) ⁻¹ᵁ A := by rw [hr]; exact w033666
  have hgen : ∀ m₁ m₂ : B.toScheme ⟶ W, m₁ = m₂ →
      ∀ (k₁ : (⊤ : B.toScheme.Opens) ≤ m₁ ⁻¹ᵁ A) (k₂ : (⊤ : B.toScheme.Opens) ≤ m₂ ⁻¹ᵁ A),
        m₁.appLE A ⊤ k₁ = m₂.appLE A ⊤ k₂ := by
    rintro m₁ m₂ rfl _ _
    rfl
  have key : A.topIso.inv ≫ r.appTop = g.appLE A B e ≫ B.topIso.inv := by
    rw [← w717018 A eA, ← w717018 B eB,
      ← w554961 r w355750, w852221 r A.ι eA w355750 w694113,
      w852221 B.ι g e eB w033666]
    exact hgen _ _ hr w694113 w033666
  have h2 := congrArg (fun ψ : Γ(W, A) ⟶ Γ(B.toScheme, ⊤) => ψ.hom x) key
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem w581418 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) :
    AlgebraicGeometry.Etale
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)) := by
  have w742647 : (f ∣_ U) ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f := morphismRestrict_ι f U
  have w955569 : IsPullback (f ∣_ U) (f ⁻¹ᵁ U).ι U.ι f := isPullback_morphismRestrict f U
  have w468883 : IsPullback ((f ⁻¹ᵁ U).ι ≫ q) (f ∣_ U) (Spec.map φ) (U.ι ≫ p) :=
    w955569.flip.paste_horiz hsq
  have w257393 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)
      ≫ w382548 K m = (f ⁻¹ᵁ U).ι ≫ q := AffineSpace.homOfVector_over _ _
  have hmo : AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) ≫ w382548 k m
      = w382548 K m ≫ Spec.map φ := by simp
  have w317636 : IsPullback (w382548 K m)
      (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) (Spec.map φ) (w382548 k m) :=
    (AffineSpace.isPullback_map (n := ULift.{u} (Fin m)) (Spec.map φ)).flip
  have hL2 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)
        ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)) ≫ w382548 k m
      = (f ⁻¹ᵁ U).ι ≫ q ≫ Spec.map φ := by
    rw [Category.assoc, hmo, ← Category.assoc, w257393, Category.assoc]
  have w043364 : ((f ∣_ U) ≫ c.map) ≫ w382548 k m = (f ⁻¹ᵁ U).ι ≫ f ≫ p := by
    rw [Category.assoc, c.w876678, ← Category.assoc, w742647, Category.assoc]
  have w407019 : AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)
      ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) = (f ∣_ U) ≫ c.map := by
    refine AffineSpace.hom_ext ?_ ?_
    · refine hL2.trans ?_
      rw [hsq.w]
      exact w043364.symm
    · intro i
      have w171211 : (AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = AffineSpace.coord (Spec (CommRingCat.of K)) i := by simp
      have w527667 : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q)
            (w526832 f c)).appTop.hom
              (AffineSpace.coord (Spec (CommRingCat.of K)) i)
          = w526832 f c i :=
        AffineSpace.homOfVector_appTop_coord _ _ i
      have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
          = U.topIso.inv.hom (c.v724479 i.down) := by
        rw [w624375.w581783]
        exact (CommRingCat.inv_hom_apply ..).symm
      simp only [AlgebraicGeometry.Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
        RingHom.comp_apply]
      rw [w171211, w527667, hc, w485752]
      exact (w527298 (A := U) (B := f ⁻¹ᵁ U) f le_rfl (f ∣_ U) w742647
        (c.v724479 i.down)).symm
  have w421984 : IsPullback
      (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)
        ≫ w382548 K m) (f ∣_ U) (Spec.map φ) (c.map ≫ w382548 k m) := by
    rw [w257393, c.w876678]
    exact w468883
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @AlgebraicGeometry.Etale) (w421984.of_right w407019 w317636).flip c.w790410

def w624375.w663095 {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) : w624375 q (f ⁻¹ᵁ U) m :=
  w624375.w430494 q (f ⁻¹ᵁ U) (w526832 f c)
    (w581418 hsq c)

theorem w624375.w508871 {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.w663095 hsq).map =
      AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c) :=
  w624375.w462867 q (f ⁻¹ᵁ U) (w526832 f c)
    (w581418 hsq c)

private theorem w524858 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) :
    U.topIso.inv ≫ (g.resLE U V hgU).appTop = g.appLE U V hgU ≫ V.topIso.inv := by
  rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]

private theorem w179289 {A B : Scheme.{u}} (g : B ⟶ A) {U : A.Opens}
    {V : B.Opens} (hgU : V ≤ g ⁻¹ᵁ U) (x : Γ(A, U)) :
    (g.resLE U V hgU).appTop.hom (U.topIso.inv.hom x)
      = V.topIso.inv.hom ((g.appLE U V hgU).hom x) := by
  have h := congrArg (fun u : Γ(A, U) ⟶ Γ(V.toScheme, ⊤) => CommRingCat.Hom.hom u x)
    (w524858 g hgU)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
  exact h

theorem w624375.w490089 {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) :
    (c.w663095 hsq).map ≫ AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ) =
      f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map := by
  rw [w624375.w508871 c hsq]
  apply AffineSpace.hom_ext
  · simp [hsq.w, w624375.w876678]
  · intro i
    have hc : c.map.appTop.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = U.topIso.inv.hom (c.v724479 i.down) := by
      rw [w624375.w581783]
      exact (CommRingCat.inv_hom_apply ..).symm
    have hL : (AffineSpace.homOfVector ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c) ≫
          AffineSpace.map (ULift.{u} (Fin m)) (Spec.map φ)).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = w526832 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [AffineSpace.map_appTop_coord]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have hR : (f.resLE U (f ⁻¹ᵁ U) le_rfl ≫ c.map).appTop.hom
            (AffineSpace.coord (Spec (CommRingCat.of k)) i)
        = w526832 f c i := by
      rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      rw [hc, w485752]
      exact w179289 f le_rfl (c.v724479 i.down)
    exact hL.trans hR.symm

@[simp] theorem w624375.w829012 {U : X.Opens} {m : ℕ} (c : w624375 p U m)
    (hsq : IsPullback q f (Spec.map φ) p) (j : Fin m) :
    (c.w663095 hsq).v724479 j = (f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.v724479 j) := by
  have h1 := AffineSpace.homOfVector_appTop_coord ((f ⁻¹ᵁ U).ι ≫ q) (w526832 f c)
    (ULift.up j : ULift.{u} (Fin m))
  rw [w624375.w581783, w624375.w508871, h1,
    w485752 f c (ULift.up j : ULift.{u} (Fin m))]
  exact CommRingCat.hom_inv_apply ..

private theorem w602760 {Z : Scheme.{u}} {A B C D : (Z.Opens)ᵒᵖ}
    (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ D) (g₄ : D ⟶ C) (x : Z.presheaf.obj A) :
    (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x) := by
  have h1 : (Z.presheaf.map g₂).hom ((Z.presheaf.map g₁).hom x)
      = (Z.presheaf.map (g₁ ≫ g₂)).hom x := by
    rw [Functor.map_comp]; rfl
  have h2 : (Z.presheaf.map g₄).hom ((Z.presheaf.map g₃).hom x)
      = (Z.presheaf.map (g₃ ≫ g₄)).hom x := by
    rw [Functor.map_comp]; rfl
  rw [h1, h2, AlgebraicGeometry.Scheme.w870747 Z (g₁ ≫ g₂) (g₃ ≫ g₄)]

private theorem w725346 {Z W : Scheme.{u}} (g : Z ⟶ W) (A : W.Opens)
    (B C : Z.Opens) (e : B ≤ g ⁻¹ᵁ A) (hCB : C ≤ B) (hCA : C ≤ g ⁻¹ᵁ A) :
    g.appLE A C hCA = g.appLE A B e ≫ Z.presheaf.map (homOfLE hCB).op := by
  have hL : g.appLE A C hCA = g.app A ≫ Z.presheaf.map (homOfLE hCA).op := rfl
  have hR : g.appLE A B e = g.app A ≫ Z.presheaf.map (homOfLE e).op := rfl
  have w428092 : Z.presheaf.map ((homOfLE e).op ≫ (homOfLE hCB).op)
      = Z.presheaf.map (homOfLE hCA).op :=
    AlgebraicGeometry.Scheme.w870747 _ _ _
  rw [hL, hR, Category.assoc, ← Functor.map_comp, w428092]

theorem w273906 (hsq : IsPullback q f (Spec.map φ) p)
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) (y : ↥Y) (hy : f.base y ∈ U) :
    ∃ (V : Y.Opens) (hV : V ≤ f ⁻¹ᵁ U) (c' : w624375 q V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m, c'.v724479 j = (f.appLE U V hV).hom (c.v724479 j) := by
  have w441031 : y ∈ (f ⁻¹ᵁ U : Y.Opens) := hy
  obtain ⟨V, w440107, hyV, w069016⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset w441031
  have hV : V ≤ f ⁻¹ᵁ U := w069016
  refine ⟨V, hV, (c.w663095 hsq).v243971 hV, w440107, hyV, fun j => ?_⟩
  have happ : f.appLE U V hV
      = f.appLE U (f ⁻¹ᵁ U) le_rfl ≫ Y.presheaf.map (homOfLE hV).op :=
    w725346 f U (f ⁻¹ᵁ U) V le_rfl hV hV
  have h2 : (f.appLE U V hV).hom (c.v724479 j)
      = (Y.presheaf.map (homOfLE hV).op).hom
          ((f.appLE U (f ⁻¹ᵁ U) le_rfl).hom (c.v724479 j)) := by
    rw [happ]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  rw [w624375.w415454 (c.w663095 hsq) hV j,
    w624375.w829012 c hsq j]
  exact h2.symm

private theorem w093409 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : D.ideal ⟨V, hV⟩ = ⊤) :
    w360251 D V = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
  rw [w830706,
    AlgebraicGeometry.Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD, Ideal.map_top]
  simp

private theorem w833216 {Z : Scheme.{u}} {V : Z.Opens}
    (hV : IsAffineOpen V) (D : Z.IdealSheafData) (hD : w360251 D V = ⊤) :
    D.ideal ⟨V, hV⟩ = ⊤ := by
  have : IsAffine V.toScheme := hV
  have e1 : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
    intro z _
    exact z.2
  have hD' : D.comap V.ι = ⊤ := by
    rw [← w830706]
    exact hD
  have h1 : Ideal.map (V.ι.appLE V ⊤ e1).hom (D.ideal ⟨V, hV⟩) = ⊤ := by
    rw [← AlgebraicGeometry.Scheme.IdealSheafData.w513275 D V.ι ⟨V, hV⟩
      ⟨⊤, isAffineOpen_top V.toScheme⟩ e1, hD']
    simp
  rw [w717018] at h1
  have w759487 : (V.topIso.hom.hom).comp (V.topIso.inv.hom) = RingHom.id _ := by
    rw [← CommRingCat.hom_comp, Iso.inv_hom_id, CommRingCat.hom_id]
  have h2 : Ideal.map V.topIso.hom.hom (Ideal.map V.topIso.inv.hom (D.ideal ⟨V, hV⟩))
      = D.ideal ⟨V, hV⟩ := by
    rw [Ideal.map_map, w759487, Ideal.map_id]
  rw [h1, Ideal.map_top] at h2
  exact h2.symm

theorem w431440 (hsq : IsPullback q f (Spec.map φ) p)
    (E : List X.IdealSheafData) (y : ↥Y) (hy : w914489 p E (f.base y)) :
    w914489 q (E.map fun D => D.comap f) y := by
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ := hy.w196662
  obtain ⟨W, hW, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', w440107, hyV, w721131⟩ :=
    w273906 hsq (c.v243971 hWU) y hxW
  refine w418904 ⟨V, hyV, m, c', a, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    simp only [List.length_map] at hi hj
    exact hinj i hi j hj t h1 h2
  · intro i hi hai
    have w640915 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'w640915).comap f := by simp
    rw [hgi]
    have h1 : w360251 (E[i]'w640915) W = ⊤ :=
      w723250 (E[i]'w640915) hWU (hnone i w640915 hai)
    have h2 : (E[i]'w640915).ideal ⟨W, hW⟩ = ⊤ :=
      w833216 hW (E[i]'w640915) h1
    refine w093409 w440107 ((E[i]'w640915).comap f) ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.w513275 (E[i]'w640915) f
      ⟨W, hW⟩ ⟨V, w440107⟩ hVW, h2, Ideal.map_top]
  · intro i hi t hai
    have w640915 : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'w640915).comap f := by simp
    rw [hgi]
    have h1 : w360251 (E[i]'w640915) W = (c.v243971 hWU).w230504 {t} :=
      w575961 hWU c (E[i]'w640915) {t} (hsome i w640915 t hai)
    have h2 : (E[i]'w640915).ideal ⟨W, hW⟩
        = Ideal.span ((c.v243971 hWU).v724479 '' ((({t} : Finset (Fin m))) : Set (Fin m))) :=
      w624375.w301477 (c.v243971 hWU) hW (E[i]'w640915) {t} h1
    refine w171447 w440107 c' ((E[i]'w640915).comap f) {t} ?_
    rw [AlgebraicGeometry.Scheme.IdealSheafData.w214996 (E[i]'w640915) f
      ⟨W, hW⟩ ⟨V, w440107⟩ hVW _ h2]
    congr 1
    rw [Set.image_image]
    exact Set.image_congr fun j _ => (w721131 j).symm

theorem w330057 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : w059955 p E)
    (D : X.IdealSheafData) (hD : D ∈ E) :
    w208929 q (D.comap f) := by
  obtain ⟨i, hi, w952469⟩ := List.mem_iff_getElem.1 hD
  refine w426211 (D.comap f) ?_
  intro y
  obtain ⟨U, hxU, m, c, a, hinj, hnone, hsome⟩ :=
    (((w992416 p E).1 hE).2 (f.base y)).w196662
  obtain ⟨W, w799750, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, hVW, c', w440107, hyV, w721131⟩ :=
    w273906 hsq (c.v243971 hWU) y hxW
  have hcomap : (D.comap f).ideal ⟨V, w440107⟩
      = Ideal.map (f.appLE W V hVW).hom (D.ideal ⟨W, w799750⟩) :=
    AlgebraicGeometry.Scheme.IdealSheafData.w513275 D f ⟨W, w799750⟩
      ⟨V, w440107⟩ hVW
  refine ⟨V, hyV, m, c', ?_⟩
  cases hai : a i with
  | none =>
      left
      have h1 := hnone i hi hai
      rw [w952469] at h1
      have h2 : w360251 D W = ⊤ := w723250 D hWU h1
      have h3 : D.ideal ⟨W, w799750⟩ = ⊤ := w833216 w799750 D h2
      rw [h3, Ideal.map_top] at hcomap
      exact w093409 w440107 (D.comap f) hcomap
  | some t =>
      right
      refine ⟨t, ?_⟩
      have h1 := hsome i hi t hai
      rw [w952469] at h1
      have h2 : w360251 D W = (c.v243971 hWU).w230504 {t} :=
        w575961 hWU c D {t} h1
      have h3 : D.ideal ⟨W, w799750⟩
          = Ideal.span ((c.v243971 hWU).v724479 '' ((({t} : Finset (Fin m)) : Finset (Fin m)) :
              Set (Fin m))) :=
        w624375.w301477 (c.v243971 hWU) w799750 D {t} h2
      refine w171447 w440107 c' (D.comap f) {t} ?_
      rw [hcomap, h3, Ideal.map_span, Set.image_image]
      exact congrArg Ideal.span (Set.image_congr fun j _ => (w721131 j).symm)

theorem w716324 [AlgebraicGeometry.Smooth p]
    (hsq : IsPullback q f (Spec.map φ) p) (E : List X.IdealSheafData) (hE : w059955 p E) :
    w059955 q (E.map fun D => D.comap f) := by
  rw [w992416]
  refine ⟨?_, ?_⟩
  · intro D hD
    rw [List.mem_map] at hD
    obtain ⟨D₀, w341762, rfl⟩ := hD
    exact w330057 hsq E hE D₀ w341762
  · intro y
    exact w431440 hsq E y
      (((w992416 p E).1 hE).2 (f.base y))

private theorem w502470 {A B : Scheme.{u}} (g : A ⟶ B) {W : B.Opens}
    (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V) (e : V ≤ g ⁻¹ᵁ W)
    (D : B.IdealSheafData) (hD : w360251 D W = ⊤) :
    w360251 (D.comap g) V = ⊤ := by
  refine w093409 hV (D.comap g) ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.w513275 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    w833216 hW D hD, Ideal.map_top]

private theorem w831571 {A B : Scheme.{u}} {w417289 w664428 : Type u} [Field w417289]
    [Field w664428] {pB : B ⟶ Spec (CommRingCat.of w417289)} {w191004 : A ⟶ Spec (CommRingCat.of w664428)}
    (g : A ⟶ B) {W : B.Opens} (hW : IsAffineOpen W) {V : A.Opens} (hV : IsAffineOpen V)
    (e : V ≤ g ⁻¹ᵁ W) {n : ℕ} (w333408 : w624375 pB W n) (w246706 : w624375 w191004 V n)
    (w721131 : ∀ j : Fin n, w246706.v724479 j = (g.appLE W V e).hom (w333408.v724479 j))
    (D : B.IdealSheafData) (T : Finset (Fin n)) (hD : w360251 D W = w333408.w230504 T) :
    w360251 (D.comap g) V = w246706.w230504 T := by
  have w477261 : D.ideal ⟨W, hW⟩ = Ideal.span (w333408.v724479 '' (T : Set (Fin n))) :=
    w624375.w301477 w333408 hW D T hD
  refine w171447 hV w246706 (D.comap g) T ?_
  rw [AlgebraicGeometry.Scheme.IdealSheafData.w513275 D g ⟨W, hW⟩ ⟨V, hV⟩ e,
    w477261, Ideal.map_span, Set.image_image]
  exact congrArg Ideal.span (Set.image_congr fun j _ => (w721131 j).symm)

theorem w422648 (hsq : IsPullback q f (Spec.map φ) p)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (w512847 : w537593 p Z E) :
    w537593 q (Z.comap f) (E.map fun D => D.comap f) := by
  refine w954014 ?_
  intro y hy
  have hx : f.base y ∈ Z.support := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap] at hy
    exact hy
  obtain ⟨U, hxU, m, c, a, S, hinj, hnone, hsome, hZU⟩ := w512847.w196662 hx
  obtain ⟨W, w799750, hxW, hWU⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset hxU
  obtain ⟨V, w525143, c', w440107, hyV, w721131⟩ :=
    w273906 hsq (c.v243971 hWU) y hxW
  refine ⟨V, hyV, m, c', a, S, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t h1 h2
    exact hinj i (by simpa using hi) j (by simpa using hj) t h1 h2
  · intro i hi hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact w502470 f w799750 w440107 w525143 _
      (w723250 _ hWU (hnone i hi' hai))
  · intro i hi t hai
    have hi' : i < E.length := by simpa using hi
    have hgi : (E.map fun D => D.comap f)[i]'hi = (E[i]'hi').comap f := by simp
    rw [hgi]
    exact w831571 f w799750 w440107 w525143 (c.v243971 hWU) c' w721131 _ {t}
      (w575961 hWU c _ {t} (hsome i hi' t hai))
  · exact w831571 f w799750 w440107 w525143 (c.v243971 hWU) c' w721131 Z S
      (w575961 hWU c Z S hZU)

end w206673

section Chosen

theorem w504609 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    IsPullback (pullback.snd p (Spec.map φ)) (pullback.fst p (Spec.map φ)) (Spec.map φ) p :=
  (IsPullback.of_hasPullback p (Spec.map φ)).flip

theorem w931171 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K) :
    AlgebraicGeometry.Smooth (pullback.snd p (Spec.map φ)) :=
  w702778 (w504609 p φ)

theorem w422447 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    {U : X.Opens} {m : ℕ} (c : w624375 p U m) (y : ↥(pullback p (Spec.map φ)))
    (hy : (pullback.fst p (Spec.map φ)).base y ∈ U) :
    ∃ (V : (pullback p (Spec.map φ)).Opens) (hV : V ≤ pullback.fst p (Spec.map φ) ⁻¹ᵁ U)
      (c' : w624375 (pullback.snd p (Spec.map φ)) V m),
      IsAffineOpen V ∧ y ∈ V ∧
        ∀ j : Fin m,
          c'.v724479 j = ((pullback.fst p (Spec.map φ)).appLE U V hV).hom (c.v724479 j) :=
  w273906 (w504609 p φ) c y hy

theorem w118932 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (y : ↥(pullback p (Spec.map φ)))
    (hy : w914489 p E ((pullback.fst p (Spec.map φ)).base y)) :
    w914489 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) y :=
  w431440 (w504609 p φ) E y hy

theorem w304152 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : w059955 p E) :
    w059955 (pullback.snd p (Spec.map φ))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  w716324 (w504609 p φ) E hE

theorem w653718 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (E : List X.IdealSheafData) (hE : w059955 p E) (D : X.IdealSheafData) (hD : D ∈ E) :
    w208929 (pullback.snd p (Spec.map φ)) (D.comap (pullback.fst p (Spec.map φ))) :=
  w330057 (w504609 p φ) E hE D hD

theorem w713337 {k K : Type u} [Field k] [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (φ : CommRingCat.of k ⟶ CommRingCat.of K)
    (Z : X.IdealSheafData) (E : List X.IdealSheafData) (w512847 : w537593 p Z E) :
    w537593 (pullback.snd p (Spec.map φ)) (Z.comap (pullback.fst p (Spec.map φ)))
      (E.map fun D => D.comap (pullback.fst p (Spec.map φ))) :=
  w422648 (w504609 p φ) Z E w512847

end Chosen

end w947660
