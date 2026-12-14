import Mathlib
import R.M61719
import R.M97060
import R.M29553
import R.M10459
import R.M91027
import R.M44920
import R.M17238
import R.M96559
import R.M00782
import R.M01475
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660

namespace w266125

@[reducible] def w026138 (A : ℕ → w015599.{u}) (T : w933046.{u}) :
    ∀ S : w933046.{u}, S.dim ≤ T.dim → ℕ → S.v623521 :=
  fun S _ j => A j S

noncomputable def w871997 (hinv : w863653.{u}) (A : ℕ → w015599.{u}) :
    w015599.{u} :=
  fun T => w302673.v746049 hinv T (w026138 A T)

@[simp] theorem w232290 (hinv : w863653.{u}) (A : ℕ → w015599.{u})
    (T : w933046.{u}) :
    w871997 hinv A T = w302673.v746049 hinv T (w026138 A T) := rfl

structure v724991 (P : ℕ → Prop) (T : w933046.{u}) : Prop where
  w644766 : P T.dim
  w916535 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)
  w518603 : (w185976 T.ideal T.mult).Nonempty
  valid : T.v225906

theorem v724991.w475139 {P : ℕ → Prop} {T : w933046.{u}} (h : v724991 P T) :
    w185976 T.ideal T.mult ≠ ∅ :=
  h.w518603.ne_empty

def w976215 {W' W : Scheme.{u}} (g : W' ⟶ W) : Prop :=
  ∀ x : ↥W', ∃ U : W'.Opens, x ∈ U ∧ IsOpenImmersion (U.ι ≫ g)

noncomputable abbrev w016510 (hinv : w863653.{u}) (A : ℕ → w015599.{u})
    (T : w933046.{u}) (w573381 : T.v225906) :
    w519411 (w461099.w679634 T w573381).w011900
      (w461099.w679634 T w573381).ideal (w461099.w679634 T w573381).mult
      (w461099.w679634 T w573381).boundary :=
  w461099.w381094 T w573381 hinv (w026138 A T)

structure w309387 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) : Prop where
  w263337 : ∀ (T : w933046.{u}) (h : v724991 P T),
    ∀ i < (w016510 hinv A T h.valid).length,
      (w016510 hinv A T h.valid).center i ≠ ⊤
  cert : ∀ (T : w933046.{u}) (h : v724991 P T), T.mult = 1 →
    ∀ i < (w016510 hinv A T h.valid).length,
      w082766 ((w016510 hinv A T h.valid).w134221.v482225 i)
        ((w016510 hinv A T h.valid).w134221.w011900 i ≫
          (w461099.w679634 T h.valid).w011900)
        ((w016510 hinv A T h.valid).w134221.ideal i) 1
        ((w016510 hinv A T h.valid).w134221.w157866 i)
        ((w016510 hinv A T h.valid).w134221.center i)
  w833226 : ∀ (T : w933046.{u}) (h : v724991 P T),
    ∃ d : w389887 T.scheme,
      w095652 (w461099.w830995 T h.valid)
        (w016510 hinv A T h.valid).tow389887.v751272 d.v751272
  w927919 : ∀ (T : w933046.{u}) (h : v724991 P T), T.boundary = [] → T.mult = 1 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.w011900 = q →
      w208929 T.w011900 (Scheme.Hom.ker e) →
    ∀ J : Y.IdealSheafData,
      (T.subst Y q J ([] : List Y.IdealSheafData)).v225906 →
      T.ideal = w896909 e J →
      w095652 (w461099.w830995 T h.valid)
        (w016510 hinv A T h.valid).tow389887.v751272
        (A 0 (T.w430183 [Scheme.Hom.ker e])).tow129261
  w127779 : ∀ (T : w933046.{u}) (h : v724991 P T),
    w185976 ((w016510 hinv A T h.valid).ideal (w016510 hinv A T h.valid).length)
      (w461099.w821039 T) = ∅

structure w846678 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) (B : w015599.{u}) : Prop where
  w953772 : w256386.{u}
  w948110 : ∀ (k : Type u) [Field k] (W' W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (g : W' ⟶ W),
      w976215 g → AlgebraicGeometry.Surjective g →
    ∀ (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W) (Z : W.IdealSheafData),
      w082766 W' (g ≫ p) (N.comap g) μ (g.base ⁻¹' Mem) (Z.comap g) →
      w082766 W p N μ Mem Z
  base_change : ∀ T : w933046.{u}, T.v225906 → P T.dim →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      (∀ x : ↥((T.v288993 L f).w430183 E').scheme,
        w900427 ((T.v288993 L f).w430183 E').ideal x ≤ (T.mult : ℕ∞)) →
      w543961 (pullback.fst T.w011900 (w719513 T.base L f))
        (w871997 hinv A ((T.v288993 L f).w430183 E')).tow129261
        (w871997 hinv A T).tow129261
  w921036 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
      (E' : List (T.v288993 L f).scheme.IdealSheafData),
      w933046.w189128 (T.v288993 L f).boundary E' →
      ((T.v288993 L f).w430183 E').v225906 →
      P ((T.v288993 L f).w430183 E').dim →
      (∀ x : ↥((T.v288993 L f).w430183 E').scheme,
        w900427 ((T.v288993 L f).w430183 E').ideal x ≤ (T.mult : ℕ∞)) →
      w095652 (pullback.fst T.w011900 (w719513 T.base L f))
        (w871997 hinv A ((T.v288993 L f).w430183 E')).tow129261
        (w871997 hinv A T).tow129261
  w162215 : ∀ (T : w933046.{u}) (h : v724991 P T) (d : w389887 T.scheme)
      (D : w462905 (w461099.w830995 T h.valid)
        (w016510 hinv A T h.valid).w134221.tow129261 d.v751272)
      (i : ℕ) (hi : i ≤ (w016510 hinv A T h.valid).length),
      w976215
        (D.comp i ((w016510 hinv A T h.valid).w323744 hi))
  w935567 : ∀ (T : w933046.{u}) (h : v724991 P T) (d : w389887 T.scheme),
      w095652 (w461099.w830995 T h.valid)
        (w016510 hinv A T h.valid).tow389887.v751272 d.v751272 →
      (∀ i ≤ d.length, IsLocallyNoetherian (d.obj i)) ∧
      (∀ i ≤ (w016510 hinv A T h.valid).length,
        IsLocallyNoetherian ((w016510 hinv A T h.valid).obj i))
  w729752 : ∀ (T : w933046.{u}) (h : v724991 P T) (d : w389887 T.scheme),
      w095652 (w461099.w830995 T h.valid)
        (w016510 hinv A T h.valid).tow389887.v751272 d.v751272 →
      d.w817765 T.w011900 (w461099.w029786 T h.valid)
        (w461099.w821039 T) T.boundary
  w590095 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (d : w389887 T.scheme) (I : T.scheme.IdealSheafData) (m : ℕ),
      d.w817765 T.w011900 I m (w302673.v064459 T).boundary →
      d.w817765 T.w011900 I m T.boundary
  order_le : ∀ T : w933046.{u}, T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (s : T.v623521) (i : ℕ), i ≤ s.length →
      ∀ x : ↥(s.tow129261.v482225 i), w900427 (s.ideal i) x ≤ (T.mult : ℕ∞)
  w903435 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g], g ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q g).boundary E' →
      ((T.w140027 Y q g).w430183 E').v225906 →
      P ((T.w140027 Y q g).w430183 E').dim →
      (∀ x : ↥((T.w140027 Y q g).w430183 E').scheme,
        w900427 ((T.w140027 Y q g).w430183 E').ideal x ≤ (T.mult : ℕ∞)) →
      w543961 g
        (w871997 hinv A ((T.w140027 Y q g).w430183 E')).tow129261
        (w871997 hinv A T).tow129261
  w534293 : ∀ T : w933046.{u}, T.v225906 → P T.dim →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (g : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth g] [AlgebraicGeometry.Surjective g], g ≫ T.w011900 = q →
    ∀ E' : List Y.IdealSheafData,
      w933046.w189128 (T.w140027 Y q g).boundary E' →
      ((T.w140027 Y q g).w430183 E').v225906 →
      P ((T.w140027 Y q g).w430183 E').dim →
      (∀ x : ↥((T.w140027 Y q g).w430183 E').scheme,
        w900427 ((T.w140027 Y q g).w430183 E').ideal x ≤ (T.mult : ℕ∞)) →
      w095652 g
        (w871997 hinv A ((T.w140027 Y q g).w430183 E')).tow129261
        (w871997 hinv A T).tow129261
  w477501 : ∀ (T : w933046.{u}) (h : v724991 P T),
      AlgebraicGeometry.Flat (w461099.w830995 T h.valid)
  w283586 : ∀ (T : w933046.{u}) (h : v724991 P T),
      AlgebraicGeometry.Surjective (w461099.w830995 T h.valid)
  w985531 : ∀ (T : w933046.{u}), T.v225906 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.w011900 = q →
    ∀ J : Y.IdealSheafData, (T.subst Y q J ([] : List Y.IdealSheafData)).v225906 →
    ∀ (ε : Y ⟶ (Scheme.Hom.ker e).subscheme),
      ε ≫ (Scheme.Hom.ker e).subschemeι = e →
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) (w896909 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).v225906 ∧
      (T.subst (Scheme.Hom.ker e).subscheme
          ((Scheme.Hom.ker e).subschemeι ≫ T.w011900) (w896909 ε J)
          ([] : List (Scheme.Hom.ker e).subscheme.IdealSheafData)).dim =
        (T.subst Y q J ([] : List Y.IdealSheafData)).dim
  w661414 : ∀ (T : w933046.{u}) (w573381 : T.v225906), T.mult = 1 →
      w461099.w029786 T w573381 = T.ideal
  w264942 : ∀ T : w933046.{u}, T.v225906 → (w302673.v064459 T).v225906
  w706583 : ∀ T : w933046.{u}, T.v225906 → T.boundary = [] →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (e : Y ⟶ T.scheme)
      [AlgebraicGeometry.IsClosedImmersion e], e ≫ T.w011900 = q →
      w208929 T.w011900 (Scheme.Hom.ker e) →
      (T.w430183 [Scheme.Hom.ker e]).v225906

end w266125

end w947660
