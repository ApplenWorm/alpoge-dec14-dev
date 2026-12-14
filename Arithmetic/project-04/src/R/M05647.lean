import Mathlib
import R.M73586
import R.M61719
import R.M97060
import R.M29553
import R.M04576
import R.M23305
import R.M40628
import R.M99909
import R.M10459
import R.M91027
import R.M30102
import R.M78032
import R.M92362
import R.M69294
import R.M37858
import R.M80040
import R.M17238
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M35643
import R.M47130
import R.M62695
import R.M89651
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

def w329855 : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] {P P' : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (q : P' ⟶ P) [AlgebraicGeometry.Etale q]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ p)]
    (A : P.IdealSheafData) (μ : ℕ) (H : P.IdealSheafData),
    w636910 k p A μ H →
      w636910 k (q ≫ p) (A.comap q) μ (H.comap q)

namespace w058008

private theorem w186890 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.fst g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g).flip hg

private theorem w023876 {X Y : Scheme.{u}} (g : Y ⟶ X) (Q : MorphismProperty Scheme.{u})
    (hQ : Q.IsStableUnderBaseChange) (hg : Q g) : Q (pullback.snd g g) :=
  hQ.of_isPullback (IsPullback.of_hasPullback g g) hg

private theorem w079817 {X Y Z : Scheme.{u}} (f : X ⟶ Y) (p : Y ⟶ Z)
    (Q : MorphismProperty Scheme.{u}) (hQ : Q.IsStableUnderComposition) (hf : Q f) (hp : Q p) :
    Q (f ≫ p) :=
  hQ.comp_mem f p hf hp

private theorem w643703 {W X Y : Scheme.{u}} (a b : W ⟶ X) (g : X ⟶ Y)
    (hab : a ≫ g = b ≫ g) (L : List Y.IdealSheafData) :
    List.map (fun D : X.IdealSheafData => D.comap a)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L)
      = List.map (fun D : X.IdealSheafData => D.comap b)
        (List.map (fun D : Y.IdealSheafData => D.comap g) L) := by
  induction L with
  | nil => simp
  | cons D L ih =>
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨?_, ih⟩
      have hD : D.comap (a ≫ g) = D.comap (b ≫ g) := by rw [hab]
      simpa using hD

private theorem w725288 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → ℕ → S.v623521)
    {S₁ S₂ : w933046.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (w302673.w172145 hinv T rc S₁ H₁).w134221.tow129261
      (w302673.w172145 hinv T rc S₂ H₂).w134221.tow129261 := by
  subst hS
  have w214820 : H₁ = H₂ := eq_of_heq hH
  subst w214820
  rfl

private theorem w489446 (w660186 : w938805.w223084.{u})
    (S' : w933046.{u})
    (hV : S'.v225906) {Y : Scheme.{u}} (f : Y ⟶ S'.scheme)
    (hf : AlgebraicGeometry.Smooth f)
    (hq : AlgebraicGeometry.QuasiCompact (f ≫ S'.w011900)) :
    w059955 (f ≫ S'.w011900)
      (List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary) := by
  have := hf
  have := hq
  have hpb := w660186.w358637 S' hV Y (f ≫ S'.w011900) f rfl
  have hs : (S'.w140027 Y (f ≫ S'.w011900) f).w011900 = f ≫ S'.w011900 :=
    w933046.w757224 S' Y (f ≫ S'.w011900) f
  have hb : (S'.w140027 Y (f ≫ S'.w011900) f).boundary
      = List.map (fun D : S'.scheme.IdealSheafData => D.comap f) S'.boundary :=
    w933046.w970315 S' Y (f ≫ S'.w011900) f
  have w937731 := hpb.w240350
  rw [hs, hb] at w937731
  exact w937731

private theorem w381907 (w254445 : w309387.{u})
    (w660186 : w938805.w223084.{u})
    (w171211 : w337546.w234254.{u}) (w393543 : w337546.w859371.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) (w939350 : S.v225906)
    (w799368 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w259850 : S.dim ≤ T.dim) (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H])
    {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (w467781 : AlgebraicGeometry.Smooth q) (w375668 : AlgebraicGeometry.Flat q)
    (w938793 : AlgebraicGeometry.Surjective q) (w081763 : AlgebraicGeometry.Etale q)
    [AlgebraicGeometry.QuasiCompact (q ≫ S.w011900)]
    [AlgebraicGeometry.LocallyOfFiniteType (q ≫ S.w011900)]
    (H' : X'.IdealSheafData)
    (w514966 : w636910 S.base (q ≫ S.w011900) (S.ideal.comap q) S.mult H')
    (w014034 : w059955 (q ≫ S.w011900) [H']) :
    w095652 q
      (w302673.w172145 hinv T (fun S' _ i => A i S')
        (w134973.w616462 S q) H').w134221.tow129261
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 := by
  have := w467781
  have := w375668
  have := w938793
  have := w081763
  have w790653 : AlgebraicGeometry.IsNoetherian S.scheme := w939350.v980632
  have w527080 : AlgebraicGeometry.IsLocallyNoetherian S.scheme := inferInstance
  have hV' : (w134973.w616462 S q).v225906 :=
    w660186.w358637 S w939350 X' (q ≫ S.w011900) q rfl
  have w005108 : (w134973.w616462 S q).dim ≤ T.dim :=
    le_trans (w660186.w535270 X' S.scheme q w939350.w658591) w259850
  refine w337546.w754330 w254445 w660186 w171211 w393543 hinv P hmono A B hspec T w790002
    S w939350 w799368 w259850 H hH w643418 q hV' w005108 H' ?_ ?_
  · intro _inst
    exact w514966
  · exact w014034

private theorem w094208 (w254445 : w309387.{u})
    (w660186 : w938805.w223084.{u})
    (w171211 : w337546.w234254.{u}) (w393543 : w337546.w859371.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (T : w933046.{u}) (w790002 : P T.dim)
    (S : w933046.{u}) (w939350 : S.v225906)
    (w799368 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (w259850 : S.dim ≤ T.dim)
    (g : S.scheme ⟶ T.scheme)
    (w322592 : AlgebraicGeometry.Etale g) (w045830 : AlgebraicGeometry.Smooth g)
    (w453261 : AlgebraicGeometry.Flat g) (w756445 : AlgebraicGeometry.Surjective g)
    (φ : T.scheme ⟶ Spec (CommRingCat.of S.base)) (hgs : S.w011900 = g ≫ φ)
    (w212832 : T.scheme.IdealSheafData) (hgi : S.ideal = w212832.comap g)
    (w875772 : List T.scheme.IdealSheafData)
    (hgb : S.boundary = List.map (fun D : T.scheme.IdealSheafData => D.comap g) w875772)
    (H : S.scheme.IdealSheafData)
    (hH : ∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
      w636910 S.base S.w011900 S.ideal S.mult H)
    (w643418 : w059955 S.w011900 [H]) :
    ∃ d : w389887 T.scheme,
      w095652 g
        (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261
        d.v751272 := by
  classical
  have := w939350.charZero
  have := w939350.smooth
  have := w939350.w921582
  have := w939350.w004176
  have := w322592
  have := w045830
  have := w453261
  have := w756445
  have w790653 : AlgebraicGeometry.IsNoetherian S.scheme := w939350.v980632
  have w005009 : TopologicalSpace.NoetherianSpace ↥S.scheme := inferInstance
  have w542120 : AlgebraicGeometry.QuasiCompact g :=
    ⟨fun U _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have w020903 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      a ≫ S.w011900 = b ≫ S.w011900 := by
    intro W a b hab
    rw [hgs, ← Category.assoc, ← Category.assoc, hab]
  have w122418 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      S.ideal.comap a = S.ideal.comap b := by
    intro W a b hab
    have hD : w212832.comap (a ≫ g) = w212832.comap (b ≫ g) := by rw [hab]
    rw [hgi]
    simpa using hD
  have w989045 : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      List.map (fun D : S.scheme.IdealSheafData => D.comap a) S.boundary
        = List.map (fun D : S.scheme.IdealSheafData => D.comap b) S.boundary := by
    intro W a b hab
    rw [hgb]
    exact w643703 a b g hab w875772
  have hcol : ∀ (W : Scheme.{u}) (a b : W ⟶ S.scheme), a ≫ g = b ≫ g →
      w134973.w616462 S a = w134973.w616462 S b := by
    intro W a b hab
    simp only [w134973.w616462, w933046.w140027]
    rw [w020903 W a b hab, w122418 W a b hab, w989045 W a b hab]
  have w525371 : AlgebraicGeometry.Etale (pullback.fst g g) :=
    w186890 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w158301 : AlgebraicGeometry.Etale (pullback.snd g g) :=
    w023876 g (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w710902 : AlgebraicGeometry.Smooth (pullback.fst g g) :=
    w186890 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w060330 : AlgebraicGeometry.Smooth (pullback.snd g g) :=
    w023876 g (@AlgebraicGeometry.Smooth : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w396573 : AlgebraicGeometry.Surjective (pullback.fst g g) :=
    w186890 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w497668 : AlgebraicGeometry.Surjective (pullback.snd g g) :=
    w023876 g (@AlgebraicGeometry.Surjective : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w790399 : AlgebraicGeometry.Flat (pullback.fst g g) :=
    w186890 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w662902 : AlgebraicGeometry.Flat (pullback.snd g g) :=
    w023876 g (@AlgebraicGeometry.Flat : MorphismProperty Scheme.{u}) inferInstance
      inferInstance
  have w146387 : AlgebraicGeometry.QuasiCompact (pullback.fst g g) :=
    w186890 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have w376242 : AlgebraicGeometry.QuasiCompact (pullback.snd g g) :=
    w023876 g (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u})
      inferInstance inferInstance
  have w231905 : AlgebraicGeometry.Smooth (pullback.fst g g) := w710902
  have w041993 : AlgebraicGeometry.Smooth (pullback.snd g g) := w060330
  have w636194 : AlgebraicGeometry.QuasiCompact (pullback.fst g g ≫ S.w011900) :=
    w079817 (pullback.fst g g) S.w011900
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have w583858 : AlgebraicGeometry.QuasiCompact (pullback.snd g g ≫ S.w011900) :=
    w079817 (pullback.snd g g) S.w011900
      (@AlgebraicGeometry.QuasiCompact : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have w637599 : AlgebraicGeometry.LocallyOfFiniteType (pullback.fst g g ≫ S.w011900) :=
    w079817 (pullback.fst g g) S.w011900
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have w078284 : AlgebraicGeometry.LocallyOfFiniteType (pullback.snd g g ≫ S.w011900) :=
    w079817 (pullback.snd g g) S.w011900
      (@AlgebraicGeometry.LocallyOfFiniteType : MorphismProperty Scheme.{u}) inferInstance
      inferInstance inferInstance
  have w500537 : pullback.snd g g ≫ g = pullback.fst g g ≫ g := pullback.condition.symm
  have w173505 : pullback.snd g g ≫ S.w011900 = pullback.fst g g ≫ S.w011900 :=
    w020903 (pullback g g) (pullback.snd g g) (pullback.fst g g) w500537
  have w547959 : S.ideal.comap (pullback.snd g g) = S.ideal.comap (pullback.fst g g) :=
    w122418 (pullback g g) (pullback.snd g g) (pullback.fst g g) w500537
  have w629714 : w134973.w616462 S (pullback.snd g g)
      = w134973.w616462 S (pullback.fst g g) :=
    hcol (pullback g g) (pullback.snd g g) (pullback.fst g g) w500537
  have w862945 : w636910 S.base (pullback.fst g g ≫ S.w011900)
      (S.ideal.comap (pullback.fst g g)) S.mult (H.comap (pullback.fst g g)) :=
    w393543 S.base S.scheme S.w011900 (pullback g g) (pullback.fst g g) S.ideal S.mult
      w939350.one_le_mult H hH
  have w177612 : w636910 S.base (pullback.snd g g ≫ S.w011900)
      (S.ideal.comap (pullback.snd g g)) S.mult (H.comap (pullback.fst g g)) :=
    w381562 S.base w173505.symm w547959.symm rfl w862945
  have w245832 : (S.w430183 [H]).v225906 :=
    { charZero := w939350.charZero
      w921582 := w939350.w921582
      w388907 := w939350.w388907
      one_le_mult := w939350.one_le_mult
      w004176 := w939350.w004176
      smooth := w939350.smooth
      w240350 := w643418 }
  have w330791 : w059955 (pullback.fst g g ≫ S.w011900) [H.comap (pullback.fst g g)] :=
    w489446 w660186 (S.w430183 [H]) w245832 (pullback.fst g g) w710902 w636194
  have w710128 : w059955 (pullback.snd g g ≫ S.w011900) [H.comap (pullback.fst g g)] := by
    rw [w173505]
    exact w330791
  have hs1 := w381907 w254445 w660186 w171211 w393543 hinv P hmono A B hspec T w790002
    S w939350 w799368 w259850 H hH w643418 (pullback.fst g g) w710902 w790399 w396573 w525371
    (H.comap (pullback.fst g g)) w862945 w330791
  have w344415 := w381907 w254445 w660186 w171211 w393543 hinv P hmono A B hspec T w790002
    S w939350 w799368 w259850 H hH w643418 (pullback.snd g g) w060330 w662902 w497668 w158301
    (H.comap (pullback.fst g g)) w177612 w710128
  have hseq : (w302673.w172145 hinv T (fun S' _ i => A i S')
        (w134973.w616462 S (pullback.snd g g))
        (H.comap (pullback.fst g g))).w134221.tow129261
      = (w302673.w172145 hinv T (fun S' _ i => A i S')
        (w134973.w616462 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).w134221.tow129261 :=
    eq_of_heq (w725288 hinv T (fun S' _ i => A i S') w629714
      (H.comap (pullback.fst g g)) (H.comap (pullback.fst g g))
      (HEq.refl (H.comap (pullback.fst g g))))
  have w088121 : w095652 (pullback.snd g g)
      (w302673.w172145 hinv T (fun S' _ i => A i S')
        (w134973.w616462 S (pullback.fst g g))
        (H.comap (pullback.fst g g))).w134221.tow129261
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 := by
    rw [← hseq]
    exact w344415
  have w031892 : w095652 (pullback.fst g g)
      ((w302673.w172145 hinv T (fun S' _ i => A i S')
          S H).w134221.tow129261.w254409 (pullback.fst g g))
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 :=
    w804897 _ _
  have w588053 : w095652 (pullback.snd g g)
      ((w302673.w172145 hinv T (fun S' _ i => A i S')
          S H).w134221.tow129261.w254409 (pullback.snd g g))
      (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261 :=
    w804897 _ _
  have e1 := w031892.v633342 hs1
  have e2 := w588053.v633342 w088121
  obtain ⟨s, hs⟩ := w473221 g
    (w302673.w172145 hinv T (fun S' _ i => A i S') S H).w134221.tow129261
    (e1.trans e2.symm)
  exact ⟨w389887.w572565 s, hs.w661406 (w389887.w978116 s).symm⟩

theorem w405684
    (w254445 : w309387.{u}) (w660186 : w938805.w223084.{u}) (hinv : w863653.{u})
    (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (A : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (A j) B)
    (w171211 : w337546.w234254.{u})
    (w393543 : w337546.w859371.{u})
    (T : w933046.{u}) (h : w266125.v724991 P T) :
    ∃ d : w389887 T.scheme,
      w095652 (w461099.w830995 T h.valid)
        (w461099.w381094 T h.valid hinv (w266125.w026138 A T)).v751272
        d.v751272 := by
  classical
  obtain ⟨d, hd⟩ :=
    w094208 w254445 w660186 w171211 w393543 hinv P hmono A B hspec
      T h.w644766
      (w461099.w679634 T h.valid) (w180780.w469634 w254445 P T h)
      (w180780.w438046 w254445 P T h)
      (w254445.w604523 T h.valid)
      (w461099.w830995 T h.valid)
      (w461099.w490376 T h.valid)
      (w461099.w340016 T h.valid)
      (w461099.w730756 T h.valid)
      (w461099.w283586 T h.valid (w254445.w943460 T h.valid h.w916535))
      T.w011900 rfl
      (w461099.w029786 T h.valid) rfl
      T.boundary rfl
      (w461099.w347473 T h.valid)
      (by
        intro _inst
        exact w180780.w759994 w254445 P T h)
      (w180780.w344590 w254445 P T h)
  have hcs : w461099.w381094 T h.valid hinv (w266125.w026138 A T)
      = w302673.w172145 hinv T (fun S' _ i => A i S')
          (w461099.w679634 T h.valid)
          (w461099.w347473 T h.valid) := by
    with_unfolding_all rfl
  refine ⟨d, ?_⟩
  rw [hcs, ← w519411.w083339]
  exact hd

end w058008

end w947660

end
