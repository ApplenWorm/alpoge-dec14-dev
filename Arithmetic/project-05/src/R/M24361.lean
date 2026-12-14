import Mathlib
import R.M92452
import R.M25534
import R.M73586
import R.M61719
import R.M97060
import R.M93428
import R.M29553
import R.M40628
import R.M18840
import R.M10459
import R.M23363
import R.M91027
import R.M89387
import R.M11996
import R.M69294
import R.M49351
import R.M17238
import R.M29989
import R.M96559
import R.M35643
import R.M47130
import R.M00782
import R.M88987
import R.M07460
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

namespace w266125

variable (hinv : w863653) (A : ℕ → w015599.{u})
variable {P : ℕ → Prop}

theorem w817169 (T : w933046.{u}) (w573381 : T.v225906) (hm : T.mult = 1) :
    w461099.w029786 T w573381 = T.ideal := by
  have := w573381.charZero
  have := w573381.w921582
  have := w573381.smooth
  simp only [w461099.w029786, hm, w947660.w338057, w947660.w609792,
    w947660.w123395]

theorem w646261 (T : w933046.{u}) (h : v724991 P T) :
    AlgebraicGeometry.Flat (w461099.w830995 T h.valid) :=
  w461099.w730756 T h.valid

private theorem w854726 (htune : w028962.{u})
    (T : w933046.{u}) (w573381 : T.v225906)
    (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (w713276 : (w185976 T.ideal T.mult).Nonempty) :
    ∀ x : ↥T.scheme,
      w900427 (w461099.w029786 T w573381) x ≤ ((w461099.w821039 T : ℕ) : ℕ∞) := by
  have := w573381.charZero
  have := w573381.smooth
  have := w573381.w921582
  have hmax : w196291 T.ideal T.mult :=
    ⟨(w152092 T.ideal T.mult).mpr w472461, w713276⟩
  have w036682 := htune.w290880.w916535 T.base T.scheme T.w011900
    T.ideal T.mult w573381.one_le_mult hmax (w827359 T.mult) (w653332 T.mult)
  have he0 : w461099.w029786 T w573381 = w460834 T.base T.w011900 T.ideal T.mult := rfl
  have he : w461099.w029786 T w573381
      = w392226 T.base T.w011900 T.ideal T.mult (w827359 T.mult) := by
    rw [he0, w338057]
  have hm : w461099.w821039 T = w827359 T.mult := rfl
  intro x
  rw [he, hm]
  exact (w152092 _ _).mp w036682 x

theorem w543806 (htune : w028962.{u}) (T : w933046.{u}) (h : v724991 P T) :
    AlgebraicGeometry.Surjective (w461099.w830995 T h.valid) :=
  w461099.w283586 T h.valid
    (w682550.w456269 T h.valid
      (w854726 htune T h.valid h.w916535 h.w518603))

theorem w976215.w361433 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [CategoryTheory.IsIso g] (hf : w976215 f) :
    w976215 (f ≫ g) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := hf x
  have := hU
  refine ⟨U, hxU, ?_⟩
  rw [← Category.assoc]
  infer_instance

theorem w976215.w994315 {X Y Z : Scheme.{u}} (f : X ⟶ Y) [CategoryTheory.IsIso f]
    (g : Y ⟶ Z) (hg : w976215 g) :
    w976215 (f ≫ g) := by
  have hsurj : Function.Surjective ⇑f.base := by
    intro y
    refine ⟨(CategoryTheory.inv f).base y, ?_⟩
    exact congrArg (fun m : Y ⟶ Y => m.base y) (CategoryTheory.IsIso.inv_hom_id f)
  intro x
  obtain ⟨U, hxU, hU⟩ := hg (f.base x)
  refine ⟨f ⁻¹ᵁ U, hxU, ?_⟩
  have : AlgebraicGeometry.IsOpenImmersion f := inferInstance
  have hrange : Set.range ((f ⁻¹ᵁ U).ι ≫ f).base = Set.range U.ι.base := by
    have h1 : Set.range ⇑((f ⁻¹ᵁ U).ι ≫ f).base
        = Set.range (⇑f.base ∘ ⇑(f ⁻¹ᵁ U).ι.base) := rfl
    rw [h1, Set.range_comp]
    simp only [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact Set.image_preimage_eq _ hsurj
  obtain ⟨φ, hfac⟩ : ∃ φ : (f ⁻¹ᵁ U).toScheme ≅ U.toScheme,
      φ.hom ≫ U.ι = (f ⁻¹ᵁ U).ι ≫ f :=
    ⟨AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((f ⁻¹ᵁ U).ι ≫ f) U.ι hrange,
      AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hrange⟩
  have heq : (f ⁻¹ᵁ U).ι ≫ f ≫ g = φ.hom ≫ U.ι ≫ g := by
    rw [← Category.assoc, ← hfac, Category.assoc]
  rw [heq]
  have := hU
  infer_instance

private theorem w697591 {W' W : Scheme.{u}} {f f' : W' ⟶ W}
    (h : f = f') (hf : w976215 f') : w976215 f := by
  subst h
  exact hf

theorem w761710 {X' X : Scheme.{u}} {g : X' ⟶ X}
    (hg : w976215 g) {t : w129261 X'} {s : w129261 X}
    (D : w462905 g t s) (i : ℕ) (hi : i ≤ t.length) :
    w976215 (D.comp i hi) := by
  revert hi
  induction i with
  | zero =>
    intro hi
    exact w697591 D.w363036
      (w976215.w994315 t.isoZero.hom (g ≫ s.isoZero.inv)
        (w976215.w361433 g s.isoZero.inv hg))
  | succ n ih =>
    intro hi
    have hn : n < t.length := hi
    exact w682550.w421815 (D.pullback n hn) (ih hn.le)

theorem w638238 (T : w933046.{u}) (h : v724991 P T)
    (d : w389887 T.scheme)
    (D : w462905 (w461099.w830995 T h.valid)
      (w016510 hinv A T h.valid).w134221.tow129261 d.v751272)
    (i : ℕ) (hi : i ≤ (w016510 hinv A T h.valid).length) :
    w976215
      (D.comp i ((w016510 hinv A T h.valid).w323744 hi)) :=
  w761710
    (w682550.w184112 T h.valid) D i
    ((w016510 hinv A T h.valid).w323744 hi)

theorem w362764 (X : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X]
    (d : w389887 X) (i : ℕ) (hi : i ≤ d.length) :
    AlgebraicGeometry.IsNoetherian (d.obj i) := by
  have hi' : i ≤ d.v751272.length := by
    rw [w389887.w390034]
    exact hi
  have h : AlgebraicGeometry.IsNoetherian (d.v751272.v482225 i) :=
    w972076 d.v751272 i hi'
  rwa [w389887.w482395] at h

theorem w092771 (w254445 : _root_.w947660.w309387.{u}) (T : w933046.{u})
    (h : v724991 P T) (d : w389887 T.scheme)
    (_hd : w095652 (w461099.w830995 T h.valid)
      (w016510 hinv A T h.valid).v751272 d.v751272) :
    (∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i)) ∧
      ∀ i ≤ (w016510 hinv A T h.valid).length,
        AlgebraicGeometry.IsLocallyNoetherian ((w016510 hinv A T h.valid).obj i) := by
  have := h.valid.w921582
  have := h.valid.w004176
  have : IsNoetherianRing ↑(CommRingCat.of T.base) := inferInstanceAs (IsNoetherianRing T.base)
  have : AlgebraicGeometry.IsNoetherian (Spec (CommRingCat.of T.base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian T.scheme :=
    w811734 T.w011900
  have w926297 := w461099.w764050 T h.valid
    (w254445.w943460 T h.valid h.w916535)
  have hvc : (w461099.w679634 T h.valid).v225906 :=
    w254445.w747064 T h.valid h.w916535 w926297
  have := hvc.w921582
  have := hvc.w004176
  have : IsNoetherianRing ↑(CommRingCat.of (w461099.w679634 T h.valid).base) :=
    inferInstanceAs (IsNoetherianRing (w461099.w679634 T h.valid).base)
  have : AlgebraicGeometry.IsNoetherian
      (Spec (CommRingCat.of (w461099.w679634 T h.valid).base)) := inferInstance
  have : AlgebraicGeometry.IsNoetherian (w461099.w679634 T h.valid).scheme :=
    w811734 (w461099.w679634 T h.valid).w011900
  constructor
  · intro i hi
    have := w362764 T.scheme d i hi
    infer_instance
  · intro i hi
    have := w362764 (w461099.w679634 T h.valid).scheme
      (w016510 hinv A T h.valid).tow389887 i hi
    infer_instance

theorem w446636 (w254445 : _root_.w947660.w309387.{u}) (T : w933046.{u})
    (w573381 : T.v225906) (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.v623521) (i : ℕ) (hi : i ≤ s.length) (x : ↥(s.v482225 i)) :
    w900427 (s.ideal i) x ≤ (T.mult : ℕ∞) :=
  w254445.w192199 T w573381 w472461 s i hi x

private theorem w218233 {X Y : Scheme.{u}} (φ : X ≅ Y)
    (J : Y.IdealSheafData) :
    w896909 φ.inv J = J.comap φ.hom := by
  have h1 : (w896909 φ.inv J).comap φ.inv = J :=
    w711317 φ.inv J
  have h2 : ((w896909 φ.inv J).comap φ.inv).comap φ.hom = w896909 φ.inv J := by
    rw [← Scheme.IdealSheafData.comap_comp, Iso.hom_inv_id, Scheme.IdealSheafData.comap_id]
  calc w896909 φ.inv J = ((w896909 φ.inv J).comap φ.inv).comap φ.hom := h2.symm
    _ = J.comap φ.hom := by rw [h1]

theorem w600168 (T : w933046.{u}) (w573381 : T.v225906) (Y : Scheme.{u})
    (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [AlgebraicGeometry.IsClosedImmersion e] (hq : e ≫ T.w011900 = q)
    (J : Y.IdealSheafData) (w513829 : (T.subst Y q J []).v225906)
    (ε : Y ⟶ (Scheme.Hom.ker e).subscheme)
    (hε : ε ≫ (Scheme.Hom.ker e).subschemeι = e) :
    (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) (w896909 ε J) []).v225906 ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) (w896909 ε J) []).dim
        = (T.subst Y q J []).dim := by
  have : CategoryTheory.Mono ((Scheme.Hom.ker e).subschemeι) := inferInstance
  have w513758 : ε = (w270152 e).inv := by
    apply (CategoryTheory.cancel_mono ((Scheme.Hom.ker e).subschemeι)).mp
    rw [hε, w572132]
  subst w513758
  have w197267 : AlgebraicGeometry.Smooth q := by
    have h := w513829.smooth
    rwa [w933046.w675270] at h
  have w012129 : AlgebraicGeometry.LocallyOfFiniteType q := by
    have h := w513829.w921582
    rwa [w933046.w675270] at h
  have w263197 : AlgebraicGeometry.QuasiCompact q := by
    have h := w513829.w004176
    rwa [w933046.w675270] at h
  have w937797 : w378854 J := by
    have h := w513829.w388907
    rwa [w933046.w024339] at h
  have w036682 : (Scheme.Hom.ker e).subschemeι ≫ T.w011900
      = (w270152 e).hom ≫ q := by
    rw [← hq, ← Category.assoc, w889211]
  have w480449 : AlgebraicGeometry.Smooth
      ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) := by
    rw [w036682]
    infer_instance
  have w661649 : AlgebraicGeometry.LocallyOfFiniteType
      ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) := by
    rw [w036682]
    infer_instance
  have w303694 : AlgebraicGeometry.QuasiCompact
      ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) := by
    rw [w036682]
    infer_instance
  have hnz : w378854 (w896909 (w270152 e).inv J) := by
    rw [w218233 (w270152 e) J]
    exact w393985 (w270152 e) J w937797
  have hdim : w217395 ((Scheme.Hom.ker e).subscheme) = w217395 Y := by
    rw [w778006, w778006,
      w914059 (Scheme.homeoOfIso (w270152 e))]
  exact ⟨⟨w573381.charZero, w661649, hnz, w573381.one_le_mult, w303694, w480449,
    w215506 ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)⟩, hdim⟩

end w266125

end w947660

end
