import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M97060
import R.M29553
import R.M28136
import R.M80962
import R.M10459
import R.M91027
import R.M38357
import R.M17238
import R.M97270
import R.M29989
import R.M96559
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

private theorem w112572 {X : Scheme.{u}} (I : X.IdealSheafData) :
    (↑I.support : Set ↥X) = Set.range (⇑I.subschemeι.base) := by
  simp

private theorem w840195 (X : Scheme.{u}) :
    IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := by
  have h2 : (↑(⊤ : X.IdealSheafData).support : Set ↥X) = ∅ :=
    (Scheme.IdealSheafData.w241542 (⊤ : X.IdealSheafData)).mp rfl
  rw [w112572] at h2
  exact Set.range_eq_empty_iff.mp h2

theorem w525272 {S X : Scheme.{u}} (σ : S ⟶ X) (J : S.IdealSheafData)
    (h : w896909 σ J = ⊤) : J = ⊤ := by
  have w441061 : (J.subschemeι ≫ σ).ker = ⊤ := by
    rw [← w630929]
    exact h
  have hle : (⊤ : X.IdealSheafData).subschemeι.ker ≤ (J.subschemeι ≫ σ).ker :=
    le_of_eq (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, w441061])
  have w512847 : IsEmpty ↥J.subscheme := by
    refine ⟨fun z => ?_⟩
    exact (w840195 X).elim
      ((IsClosedImmersion.lift (⊤ : X.IdealSheafData).subschemeι (J.subschemeι ≫ σ) hle).base z)
  rw [Scheme.IdealSheafData.w241542, w112572,
    Set.range_eq_empty_iff]
  exact w512847

private theorem w122719 (T : w933046.{u}) (h : T.boundary = []) :
    (w302673.v064459 T).boundary = [] := by
  unfold w302673.v064459
  simp [h]

private theorem w114036 (T : w933046.{u})
    (hft : AlgebraicGeometry.LocallyOfFiniteType T.w011900) (h : T.mult = 1) :
    T.w634298 hft := by
  unfold w933046.w634298
  simp only [h]
  apply w324803

private theorem w631708 {S₁ S₂ : w933046.{u}} (h : S₁ = S₂)
    (L : w015599.{u}) : HEq (L S₁).tow129261 (L S₂).tow129261 := by
  cases h
  rfl

namespace w266125

theorem w316615
    (hinv : w863653.{u}) (P Q : ℕ → Prop) (A : ℕ → w015599.{u})
    (L L' : w015599.{u})
    (w254445 : w309387 hinv P A)
    (w262368 : w846678 hinv P A L)
    (w157548 : ∀ j : ℕ, w883508 P j (A j) L)
    (w800715 : w715467 Q L L')
    (w644076 : ∀ a b : ℕ, a < b → P b → Q a)
    (T : w933046.{u}) (w573381 : T.v225906) (hP : P T.dim) (w472461 : T.w498137)
    (w340201 : T.boundary = []) (w098827 : T.mult = 1)
    (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
    [IsClosedImmersion e] (hq : e ≫ T.w011900 = q)
    (w387345 : w208929 T.w011900 (Scheme.Hom.ker e))
    (J : Y.IdealSheafData) (w679821 : (T.subst Y q J []).v225906)
    (w425094 : (T.subst Y q J []).dim < T.dim)
    (w371861 : T.ideal = w896909 e J) :
    w974216 e (L (T.subst Y q J [])).tow129261
      (w871997 hinv A T).tow129261 := by
  have w955860 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞) :=
    (w933046.w078772 T).mp w472461
  have w598248 : Q (T.subst Y q J []).dim := w644076 _ _ w425094 hP
  by_cases hemp : w185976 T.ideal T.mult = ∅
  · have hlen0 : (w871997 hinv A T).length = 0 :=
      w816527 hinv P A T w573381 hP w955860 hemp
    have h1 : w185976 T.ideal 1 = ∅ := by
      rw [← w098827]
      exact hemp
    have hsupp : (↑T.ideal.support : Set ↥T.scheme) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx1 : x ∈ w185976 T.ideal 1 := (w344998 T.ideal x).mpr hx
      rw [h1] at hx1
      exact hx1
    have htop : T.ideal = ⊤ :=
      (Scheme.IdealSheafData.w241542 T.ideal).mpr hsupp
    have w834774 : J = ⊤ := by
      refine w525272 e J ?_
      rw [← w371861]
      exact htop
    have hS : (L (T.subst Y q J [])).length = 0 := by
      refine w800715.w695761 (T.subst Y q J []) w679821 w598248 ?_
      rw [w933046.w024339, w933046.w767969, w834774, w098827]
      exact w891125 1 le_rfl
    exact w974216.w306336 e _ _ hS hlen0
  · have w713276 : (w185976 T.ideal T.mult).Nonempty := Set.nonempty_iff_ne_empty.mpr hemp
    have hH : v724991 P T := ⟨hP, w955860, w713276, w573381⟩
    have w158879 : v724991 P (w302673.v064459 T) := hH.v064459 w262368
    have w773264 : (w302673.v064459 T).boundary = [] := w122719 T w340201
    have w898539 : (w302673.v064459 T).mult = 1 := w098827
    have w641307 : e ≫ (w302673.v064459 T).w011900 = q := hq
    have w725481 : w208929 (w302673.v064459 T).w011900 (Scheme.Hom.ker e) := w387345
    have w760918 : ((w302673.v064459 T).subst Y q J []).v225906 := w679821
    have w084851 : (w302673.v064459 T).ideal = w896909 e J := w371861
    have hci : @IsClosedImmersion Y (w302673.v064459 T).scheme e :=
      inferInstanceAs (IsClosedImmersion e)
    have w635002 : w095652 (w461099.w830995 (w302673.v064459 T) w158879.valid)
        (w016510 hinv A (w302673.v064459 T) w158879.valid).v751272
        (A 0 ((w302673.v064459 T).w430183 [Scheme.Hom.ker e])).tow129261 :=
      w254445.w927919 (w302673.v064459 T) w158879 w773264 w898539 Y q e w641307 w725481 J w760918 w084851
    obtain ⟨d, hm, hpb, w137697⟩ := w284654 hinv P A L w254445 w262368 T hH
    have w947021 := w262368.w477501 (w302673.v064459 T) w158879
    have hsurj := w262368.w283586 (w302673.v064459 T) w158879
    have hequiv : d.v751272.v472058
        (A 0 ((w302673.v064459 T).w430183 [Scheme.Hom.ker e])).tow129261 :=
      @w095652.v478784 _ _ _ w947021 hsurj _ _ _ _ hpb w635002 (w129261.w151141 _)
    have w735186 : (w871997 hinv A T).tow129261 = d.v751272 := by
      rw [w137697, ← w461099.w732406 T d hm]
      exact w461099.w279951 T d hm
    have w656448 :
        (A 0 ((w302673.v064459 T).w430183 [Scheme.Hom.ker e])).tow129261.v472058
          (w871997 hinv A T).tow129261 := by
      rw [w735186]
      exact hequiv.symm
    have w359727 : (w270152 e).inv ≫ (Scheme.Hom.ker e).subschemeι = e :=
      w572132 e
    have w145686 : AlgebraicGeometry.Smooth ((w270152 e).inv) := inferInstance
    have w616940 : AlgebraicGeometry.Surjective ((w270152 e).inv) := inferInstance
    have w770963 := w262368.w985531 T w573381 Y q e hq J w679821 (w270152 e).inv w359727
    have w180265 : ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).v225906 :=
      w262368.w706583 T w573381 w340201 Y q e hq w387345
    have w661979 : P ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).dim := by
      rw [w933046.w137929]
      exact hP
    have w651534 : ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).w498137 := by
      rw [w933046.w078772]
      exact w955860
    have w026697 : AlgebraicGeometry.LocallyOfFiniteType
        ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).w011900 :=
      w180265.w921582
    have w236145 : ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).mult = 1 := by
      rw [w933046.w754767]
      exact w898539
    have w587912 : ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).w634298 w026697 :=
      w114036 _ w026697 w236145
    have w527841 : 0 < ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]).boundary.length := by
      rw [w933046.w893200]
      exact Nat.zero_lt_one
    have w069016 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).v225906 := w770963.1
    have w440627 : (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).dim < T.dim := by
      rw [w770963.2]
      exact w425094
    have w444690 : T.ideal
        = w896909 (Scheme.Hom.ker e).subschemeι
            (w896909 (w270152 e).inv J) := by
      have h1 := w672477 (w270152 e).inv
        (Scheme.Hom.ker e).subschemeι (w896909 (w270152 e).inv J)
      rw [w351367, w359727] at h1
      rw [w371861]
      exact h1
    have w298001 : w974216 (Scheme.Hom.ker e).subschemeι
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
            (w896909 (w270152 e).inv J) [])).tow129261
        (A 0 ((w302673.v064459 T).w430183 [Scheme.Hom.ker e])).tow129261 :=
      (w157548 0).pushforward ((w302673.v064459 T).w430183 [Scheme.Hom.ker e]) w180265
        w661979 w651534 w587912 w527841 w236145 (w896909 (w270152 e).inv J) w069016 w440627 w444690
    have w000541 : Q (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).dim := w644076 _ _ w440627 hP
    have w291124 : (w270152 e).inv ≫ (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).w011900 = q := by
      have h0 : (w270152 e).inv
          ≫ ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) = q := by
        rw [← Category.assoc, w359727]
        exact hq
      exact h0
    have w798736 : ((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).w140027 Y q
          (w270152 e).inv).w430183 []
        = T.subst Y q J [] := by
      show T.subst Y q
          ((w896909 (w270152 e).inv J).comap (w270152 e).inv) []
        = T.subst Y q J []
      rw [w351367]
    have hbe : w933046.w189128
        ((T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
          (w896909 (w270152 e).inv J) []).w140027 Y q
            (w270152 e).inv).boundary [] :=
      w933046.w189128.v419109 []
    have hvalid' : (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).w140027 Y q
          (w270152 e).inv).w430183 []).v225906 := by
      rw [w798736]
      exact w679821
    have hQ' : Q (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).w140027 Y q
          (w270152 e).inv).w430183 []).dim := by
      rw [w798736]
      exact w598248
    have hstrict := @w715467.w534293 Q L L' w800715
      (T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []) w069016 w000541 Y q ((w270152 e).inv)
      w145686 w616940 w291124 [] hbe hvalid' hQ'
    have w102878 : (L (((T.subst (Scheme.Hom.ker e).subscheme
        ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
        (w896909 (w270152 e).inv J) []).w140027 Y q
          (w270152 e).inv).w430183 [])).tow129261
        = (L (T.subst Y q J [])).tow129261 :=
      eq_of_heq (w631708 w798736 L)
    have w686190 : w095652 ((w270152 e).inv)
        (L (T.subst Y q J [])).tow129261
        (L (T.subst (Scheme.Hom.ker e).subscheme
            ((Scheme.Hom.ker e).subschemeι ≫ T.w011900)
            (w896909 (w270152 e).inv J) [])).tow129261 := by
      rw [← w102878]
      exact hstrict
    have w055450 : w974216 e (L (T.subst Y q J [])).tow129261
        (A 0 ((w302673.v064459 T).w430183 [Scheme.Hom.ker e])).tow129261 :=
      w974216.w361433 (w270152 e).inv (Scheme.Hom.ker e).subschemeι e
        w359727.symm w686190 w298001
    exact w974216.v230986 e w055450 w656448

end w266125

end w947660
