import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M97060
import R.M29553
import R.M04576
import R.M40628
import R.M99909
import R.M10459
import R.M91027
import R.M81686
import R.M85715
import R.M47791
import R.M92362
import R.M69294
import R.M37858
import R.M80040
import R.M17238
import R.M97270
import R.M62783
import R.M29989
import R.M96559
import R.M47902
import R.M15555
import R.M35643
import R.M47130
import R.M62695
import R.M22408
import R.M01475
import R.M88987
import R.M04054
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace w947660

namespace w894219

def w513796 (T : w933046.{u}) (L : Type u) [Field L] (f : T.base →+* L) :
    (w302673.v064459 T).base →+* L := f

def w810483 (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L]
    (f : A.base →+* L) : (w461099.w679634 A w573381).base →+* L := f

theorem w499632 (T : w933046.{u}) (w573381 : T.v225906) :
    (w461099.w679634 T w573381).w011900 = w461099.w830995 T w573381 ≫ T.w011900 :=
  w461099.w020139 T w573381

theorem w564957 (T : w933046.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) :
    AlgebraicGeometry.Surjective (pullback.fst T.w011900 (w719513 T.base L f)) :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective)
    (CategoryTheory.IsPullback.of_hasPullback T.w011900 (w719513 T.base L f)).flip
    (w947660.w489979 T.base L f)

theorem w059371 (T : w933046.{u}) (L : Type u) [Field L]
    (f : T.base →+* L)
    (w472461 : ∀ y : ↥(T.v288993 L f).scheme,
      w900427 (T.v288993 L f).ideal y
        = w900427 T.ideal ((pullback.fst T.w011900 (w719513 T.base L f)) y))
    (hemp : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    w185976 (T.v288993 L f).ideal T.mult = (∅ : Set ↥(T.v288993 L f).scheme) := by
  apply Set.subset_empty_iff.mp
  intro y hy
  have h1 := (w995370 (T.v288993 L f).ideal T.mult y).1 hy
  rw [w472461 y] at h1
  have h2 : (pullback.fst T.w011900 (w719513 T.base L f)) y ∈ w185976 T.ideal T.mult :=
    (w995370 T.ideal T.mult _).2 h1
  rw [hemp] at h2
  simp at h2

def w108484 : Prop :=
  ∀ (T : w933046.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.v225906 → (T.v288993 L f).v225906

def w698680 : Prop :=
  ∀ (T : w933046.{u}) (L : Type u) [Field L] [CharZero L] (f : T.base →+* L),
    T.v225906 → ∀ y : ↥(T.v288993 L f).scheme,
      w900427 (T.v288993 L f).ideal y
        = w900427 T.ideal ((pullback.fst T.w011900 (w719513 T.base L f)) y)

def w751240 : Prop :=
  ∀ (S : w933046.{u}) (L : Type u) [Field L] [CharZero L] (f : S.base →+* L),
    S.v225906 → (S.v288993 L f).v225906 →
    ∀ H : S.scheme.IdealSheafData,
      (∀ [AlgebraicGeometry.LocallyOfFiniteType S.w011900],
        w636910 S.base S.w011900 S.ideal S.mult H) →
      w059955 S.w011900 [H] →
      ((∀ [AlgebraicGeometry.LocallyOfFiniteType (S.v288993 L f).w011900],
          w636910 (S.v288993 L f).base (S.v288993 L f).w011900
            (S.v288993 L f).ideal (S.v288993 L f).mult
            (H.comap (pullback.fst S.w011900 (w719513 S.base L f)))) ∧
        w059955 (S.v288993 L f).w011900
          [H.comap (pullback.fst S.w011900 (w719513 S.base L f))])

private theorem w651390 {X Y Z W V : Scheme.{u}}
    (p : X ⟶ Y) (q : Y ⟶ W) (b : Y ⟶ Z) (c : Z ⟶ W) (r : X ⟶ V) (s : V ⟶ W)
    (hq : q = b ≫ c) (h : p ≫ q = r ≫ s) :
    (p ≫ b) ≫ c = r ≫ s := by
  rw [Category.assoc, ← hq]
  exact h

theorem w139822 (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L]
    (f : A.base →+* L) :
    (pullback.fst (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
        ≫ w461099.w830995 A w573381) ≫ A.w011900
      = pullback.snd (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
        ≫ w719513 A.base L f :=
  w651390
    (pullback.fst (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
    (w461099.w679634 A w573381).w011900
    (w461099.w830995 A w573381)
    A.w011900
    (pullback.snd (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
    (w719513 A.base L f)
    (w499632 A w573381)
    pullback.condition

def w810148 (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L]
    (f : A.base →+* L) :
    ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).scheme ⟶
      (A.v288993 L f).scheme :=
  pullback.lift
    (pullback.fst (w461099.w679634 A w573381).w011900
        (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
      ≫ w461099.w830995 A w573381)
    (pullback.snd (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
    (w139822 A w573381 L f)

abbrev w492116 (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L]
    (f : A.base →+* L) (hv' : (A.v288993 L f).v225906) : Scheme.{u} :=
  pullback (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)

private theorem w482657 (p : Prop) (i : Decidable p) :
    (@decide p i = true) ↔ p := by
  cases i with
  | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
  | isFalse h => exact ⟨fun hb => Bool.noConfusion hb, fun hp => absurd hp h⟩

private theorem w203526 (p : Prop) (i : Decidable p) :
    ((!(@decide p i)) = true) ↔ ¬ p := by
  cases i with
  | isTrue h => exact ⟨fun hb => Bool.noConfusion hb, fun hn => absurd h hn⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

private theorem w860187 {X : Scheme.{u}}
    {q : X.IdealSheafData → Bool} (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (E : List X.IdealSheafData) :
    w933046.w063304 E = List.filter q E := by
  unfold w933046.w063304
  refine congrArg (fun r => List.filter r E) (funext fun D => ?_)
  refine Bool.eq_iff_iff.mpr ?_
  rw [hq D]
  exact w203526 _ _

private theorem w575913 {X Y : Scheme.{u}} (g : X ⟶ Y)
    (p : Y.IdealSheafData → Bool) (q : X.IdealSheafData → Bool)
    (hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D) (E : List Y.IdealSheafData) :
    List.filter q (List.map (fun D => D.comap g) E)
      = List.map (fun D => D.comap g) (List.filter p E) := by
  induction E with
  | nil => simp
  | cons D E ih =>
      cases hD : p D
      · simp [hpq D, hD, ih]
      · simp [hpq D, hD, ih]

private theorem w756477 {X Y : Scheme.{u}} (g : X ⟶ Y)
    [AlgebraicGeometry.Surjective g]
    {p : Y.IdealSheafData → Bool} {q : X.IdealSheafData → Bool}
    {E : List Y.IdealSheafData} {E' : List X.IdealSheafData}
    (hp : ∀ D : Y.IdealSheafData, p D = true ↔ D ≠ ⊤)
    (hq : ∀ D : X.IdealSheafData, q D = true ↔ D ≠ ⊤)
    (w004449 : w933046.w063304 (List.map (fun D => D.comap g) E)
      = w933046.w063304 E') :
    List.filter q E' = List.map (fun D => D.comap g) (List.filter p E) := by
  have hpq : ∀ D : Y.IdealSheafData, q (D.comap g) = p D := by
    intro D
    refine Bool.eq_iff_iff.mpr ?_
    rw [hq, hp]
    exact w718677 g D
  have h1 : List.filter q (List.map (fun D => D.comap g) E) = List.filter q E' := by
    rw [← w860187 hq (List.map (fun D => D.comap g) E),
      ← w860187 hq E']
    exact w004449
  rw [← h1]
  exact w575913 g p q hpq E

theorem w906919 (T : w933046.{u}) (L : Type u) [Field L]
    (f : T.base →+* L) (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E') :
    w302673.v064459 ((T.v288993 L f).w430183 E')
      = (w302673.v064459 T).v288993 L (w513796 T L f) := by
  have hsurj : AlgebraicGeometry.Surjective
      (pullback.fst T.w011900 (w719513 T.base L f)) :=
    w564957 T L f
  have hb : (w302673.v064459 ((T.v288993 L f).w430183 E')).boundary
      = List.map (fun D => D.comap (pullback.fst T.w011900 (w719513 T.base L f)))
          (w302673.v064459 T).boundary := by
    rw [w302673.w157466, w302673.w157466,
      w933046.w893200]
    refine w756477
      (pullback.fst T.w011900 (w719513 T.base L f)) ?_ ?_ ?_
    · intro _
      exact w482657 _ _
    · intro _
      exact w482657 _ _
    · have h := (w933046.w384787 ((T.v288993 L f).boundary) E').mp hE
      rw [w933046.w255844] at h
      exact h
  exact congrArg (fun E : List (T.v288993 L f).scheme.IdealSheafData =>
    (T.v288993 L f).w430183 E) hb

private theorem w522135 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (I : X.IdealSheafData) : ((I.comap p).comap c).comap q = I.comap (q ≫ c ≫ p) := by
  simp [Scheme.IdealSheafData.comap_comp]

private theorem w163587 {Q S Y X : Scheme.{u}} (q : Q ⟶ S) (c : S ⟶ Y) (p : Y ⟶ X)
    (E : List X.IdealSheafData) :
    List.map (fun D => D.comap q)
        (List.map (fun D => D.comap c) (List.map (fun D => D.comap p) E))
      = List.map (fun D => D.comap (q ≫ c ≫ p)) E := by
  induction E with
  | nil => rfl
  | cons D w056248 ih => simp only [List.map_cons, w522135, ih]

private theorem w164139 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (I : X.IdealSheafData) (I₁ : S₁.IdealSheafData) (I₂ : S₂.IdealSheafData)
    (h₁ : I₁ = (I.comap p₁).comap c₁) (h₂ : I₂ = (I.comap p₂).comap c₂)
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    I₁.comap q₁ = I₂.comap q₂ := by
  subst h₁
  subst h₂
  rw [w522135, w522135, hk]

private theorem w225763 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (E : List X.IdealSheafData) (E₁ : List S₁.IdealSheafData) (E₂ : List S₂.IdealSheafData)
    (h₁ : E₁ = List.map (fun D => D.comap c₁) (List.map (fun D => D.comap p₁) E))
    (h₂ : E₂ = List.map (fun D => D.comap c₂) (List.map (fun D => D.comap p₂) E))
    (hk : q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂) :
    List.map (fun D => D.comap q₁) E₁ = List.map (fun D => D.comap q₂) E₂ := by
  subst h₁
  subst h₂
  rw [w163587, w163587, hk]

private theorem w870255 {Q S₁ S₂ Y W : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y) (c₂ : S₂ ⟶ Y) (sY : Y ⟶ W)
    (s₁ : S₁ ⟶ W) (s₂ : S₂ ⟶ W)
    (h₁ : s₁ = c₁ ≫ sY) (h₂ : c₂ ≫ sY = s₂) (hpc : q₁ ≫ c₁ = q₂ ≫ c₂) :
    q₁ ≫ s₁ = q₂ ≫ s₂ := by
  subst h₁
  subst h₂
  rw [← Category.assoc, hpc, Category.assoc]

private theorem w354664 {Q S₁ S₂ Y₁ Y₂ X : Scheme.{u}}
    (q₁ : Q ⟶ S₁) (q₂ : Q ⟶ S₂) (c₁ : S₁ ⟶ Y₁) (p₁ : Y₁ ⟶ X) (cc : S₂ ⟶ Y₁)
    (c₂ : S₂ ⟶ Y₂) (p₂ : Y₂ ⟶ X)
    (hpc : q₁ ≫ c₁ = q₂ ≫ cc) (hcf : cc ≫ p₁ = c₂ ≫ p₂) :
    q₁ ≫ c₁ ≫ p₁ = q₂ ≫ c₂ ≫ p₂ := by
  rw [← Category.assoc, hpc, Category.assoc, hcf]

private theorem w494322 (k : Type u) [Field k] (Y : Scheme.{u})
    (q q' : Y ⟶ Spec (CommRingCat.of k)) (I I' : Y.IdealSheafData) (m : ℕ)
    (E E' : List Y.IdealSheafData) (hq : q = q') (hI : I = I') (hE : E = E') :
    w933046.mk k Y q I m E = w933046.mk k Y q' I' m E' := by
  subst hq
  subst hI
  subst hE
  rfl

theorem w127365 (hderiv : w367213.{u})
    (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L] [CharZero L]
    (f : A.base →+* L) (hv' : (A.v288993 L f).v225906) :
    (w461099.w679634 (A.v288993 L f) hv').w140027
        (w492116 A w573381 L f hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)
          ≫ (w461099.w679634 (A.v288993 L f) hv').w011900)
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))
      = ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).w140027
        (w492116 A w573381 L f hv')
        (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)
          ≫ ((w461099.w679634 A w573381).v288993 L
              (w810483 A w573381 L f)).w011900)
        (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f)) := by
  have hcf : w810148 A w573381 L f ≫ pullback.fst A.w011900 (w719513 A.base L f)
      = pullback.fst (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
        ≫ w461099.w830995 A w573381 := by
    unfold w810148
    exact pullback.lift_fst _ _ _
  have hcs : w810148 A w573381 L f ≫ (A.v288993 L f).w011900
      = ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).w011900 := by
    simp only [w933046.w697028]
    unfold w810148
    exact pullback.lift_snd _ _ _
  have hT : w461099.w029786 (A.v288993 L f) hv'
      = (w461099.w029786 A w573381).comap
        (pullback.fst A.w011900 (w719513 A.base L f)) := by
    have : CharZero A.base := w573381.charZero
    have : AlgebraicGeometry.Smooth A.w011900 := w573381.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType A.w011900 := w573381.w921582
    have : AlgebraicGeometry.Smooth (pullback.snd A.w011900 (w719513 A.base L f)) :=
      hv'.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType
        (pullback.snd A.w011900 (w719513 A.base L f)) := hv'.w921582
    exact w625343 hderiv A.base L f A.w011900
      (pullback.snd A.w011900 (w719513 A.base L f))
      (pullback.fst A.w011900 (w719513 A.base L f))
      (IsPullback.of_hasPullback A.w011900 (w719513 A.base L f)) A.ideal A.mult
  have w036682 :
      pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)
          ≫ w461099.w830995 (A.v288993 L f) hv'
            ≫ pullback.fst A.w011900 (w719513 A.base L f)
        = pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)
          ≫ pullback.fst (w461099.w679634 A w573381).w011900
              (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
            ≫ w461099.w830995 A w573381 :=
    w354664 _ _ _ _ (w810148 A w573381 L f) _ _ pullback.condition hcf
  have hI1 : (w461099.w679634 (A.v288993 L f) hv').ideal
      = ((w461099.w029786 A w573381).comap
          (pullback.fst A.w011900 (w719513 A.base L f))).comap
        (w461099.w830995 (A.v288993 L f) hv') := by
    rw [w461099.w505759, hT]
    exact rfl
  have hI2 : ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).ideal
      = ((w461099.w029786 A w573381).comap (w461099.w830995 A w573381)).comap
        (pullback.fst (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))) := by
    rw [w933046.w013492, w461099.w505759]
    exact rfl
  have w400209 : (w461099.w679634 (A.v288993 L f) hv').boundary
      = List.map (fun D => D.comap (w461099.w830995 (A.v288993 L f) hv'))
        (List.map (fun D => D.comap (pullback.fst A.w011900 (w719513 A.base L f)))
          A.boundary) := by
    rw [w461099.w921536, w933046.w255844]
    exact rfl
  have w238992 : ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).boundary
      = List.map (fun D => D.comap
            (pullback.fst (w461099.w679634 A w573381).w011900
              (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))))
        (List.map (fun D => D.comap (w461099.w830995 A w573381)) A.boundary) := by
    rw [w933046.w255844, w461099.w921536]
    exact rfl
  have w387345 :
      pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)
          ≫ (w461099.w679634 (A.v288993 L f) hv').w011900
        = pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)
          ≫ ((w461099.w679634 A w573381).v288993 L
              (w810483 A w573381 L f)).w011900 :=
    w870255 _ _ _ _ _ _ _
      (w461099.w020139 (A.v288993 L f) hv') hcs pullback.condition
  have w953038 :
      (w461099.w679634 (A.v288993 L f) hv').ideal.comap
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f))
        = ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).ideal.comap
          (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)) :=
    w164139 _ _ _ _ _ _ _ _ _ hI1 hI2 w036682
  have w700477 :
      List.map
          (fun D => D.comap (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
          (w461099.w679634 (A.v288993 L f) hv').boundary
        = List.map
          (fun D => D.comap (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
          ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).boundary :=
    w225763 _ _ _ _ _ _ _ _ _ w400209 w238992 w036682
  exact w494322 L (w492116 A w573381 L f hv') _ _ _ _
    (w461099.w679634 (A.v288993 L f) hv').mult _ _ w387345 w953038 w700477

private theorem w813304 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Flat b) : AlgebraicGeometry.Flat fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip hb

private theorem w687341 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Surjective b) : AlgebraicGeometry.Surjective fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Surjective) sq.flip hb

private theorem w670361 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd : W ⟶ Y}
    {a : X ⟶ Z} {b : Y ⟶ Z} (sq : CategoryTheory.IsPullback fst snd a b)
    (hb : AlgebraicGeometry.Smooth b) : AlgebraicGeometry.Smooth fst :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip hb

private theorem w841074 {W X Y Z : Scheme.{u}} {fst : W ⟶ X} {snd w604218 : W ⟶ Y}
    {a a' : X ⟶ Z} {b : Y ⟶ Z} (h : CategoryTheory.IsPullback fst snd a b)
    (hs : w604218 = snd) (ha : a = a') : CategoryTheory.IsPullback fst w604218 a' b := by
  subst hs
  subst ha
  exact h

private theorem w835557 (A : w933046.{u}) (w573381 : A.v225906)
    (L : Type u) [Field L] (f : A.base →+* L) :
    CategoryTheory.IsPullback
      (pullback.fst (w461099.w679634 A w573381).w011900
        (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
      (w810148 A w573381 L f)
      (w461099.w830995 A w573381)
      (pullback.fst A.w011900 (w719513 A.base L f)) := by
  have hfst : w810148 A w573381 L f ≫ pullback.fst A.w011900 (w719513 A.base L f)
      = pullback.fst (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))
        ≫ w461099.w830995 A w573381 := pullback.lift_fst _ _ _
  have hsnd : w810148 A w573381 L f ≫ pullback.snd A.w011900 (w719513 A.base L f)
      = pullback.snd (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)) :=
    pullback.lift_snd _ _ _
  refine CategoryTheory.IsPullback.of_bot ?_ hfst.symm
    (CategoryTheory.IsPullback.of_hasPullback A.w011900 (w719513 A.base L f))
  exact w841074
    (CategoryTheory.IsPullback.of_hasPullback (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
    hsnd (w499632 A w573381)

private theorem w689552 (S : w933046.{u}) (hV : S.v225906)
    (H : S.scheme.IdealSheafData) (w937731 : w059955 S.w011900 [H]) :
    (S.w430183 [H]).v225906 :=
  ⟨hV.charZero, hV.w921582, hV.w388907, hV.one_le_mult,
    hV.w004176, hV.smooth, w937731⟩

private theorem w744257
    {w174642 w839467 w839632 w585806 w431168 w359868 : Scheme.{u}}
    (hh : w839467 ⟶ w174642) (g : w839632 ⟶ w174642) (g' : w585806 ⟶ w839467) (p : w431168 ⟶ w839467) (w191004 : w431168 ⟶ w839632)
    (q₁ : w359868 ⟶ w585806) (q₂ : w359868 ⟶ w431168)
    (hfh : AlgebraicGeometry.Flat hh) (hfq : AlgebraicGeometry.Flat q₁)
    (hfg' : AlgebraicGeometry.Flat g')
    (hsq : AlgebraicGeometry.Surjective q₁) (w126464 : AlgebraicGeometry.Surjective g')
    (w896916 : q₁ ≫ g' = q₂ ≫ p) (w886000 : p ≫ hh = w191004 ≫ g)
    (u : w129261 w359868) (w131807 : w129261 w585806) (w975566 : w129261 w431168) (w975141 : w129261 w839632)
    (dA : w129261 w174642) (w187344 : w129261 w839467)
    (hX : w095652 q₁ u w131807) (hY : w095652 q₂ u w975566)
    (w512847 : w095652 w191004 w975566 w975141)
    (w143579 : w095652 g w975141 dA) (w600512 : w095652 g' w131807 w187344) :
    w095652 hh w187344 dA := by
  have := hfh
  have := hfq
  have := hfg'
  have := hsq
  have := w126464
  have hfc : AlgebraicGeometry.Flat (q₁ ≫ g') := inferInstance
  have w890153 : AlgebraicGeometry.Surjective (q₁ ≫ g') := inferInstance
  have w064955 : w095652 (q₁ ≫ g') u w187344 := hX.comp w600512
  have M2 : w095652 (q₂ ≫ (w191004 ≫ g)) u dA := hY.comp (w512847.comp w143579)
  have hcomp : (q₁ ≫ g') ≫ hh = q₂ ≫ (w191004 ≫ g) := by
    rw [w896916, Category.assoc, w886000]
  have w420077 : w095652 ((q₁ ≫ g') ≫ hh) u dA := M2.v200337 hcomp.symm
  have w654583 : w095652 (q₁ ≫ g') u (dA.w254409 hh) := w420077.v340969
  have heqv : w187344.v472058 (dA.w254409 hh) := w064955.v478784 w654583 (w129261.w151141 u)
  exact (w804897 dA hh).w548173 heqv.symm

private theorem w188440
    (hderiv : w367213.{u}) (w254445 : _root_.w947660.w309387.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (w889322 : ℕ → w015599.{u}) (w912200 : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (w889322 j) w912200)
    (w286657 : w496400.{u} P)
    (w619859 : w108484.{u}) (w290902 : w698680.{u}) (w432567 : w751240.{u})
    (A : w933046.{u}) (w573381 : A.v225906) (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    (w947021 : AlgebraicGeometry.Flat (pullback.fst (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))))
    (w048444 : w266125.v724991 P A) (w217700 : w266125.v724991 P (A.v288993 L f))
    (w438205 : ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).dim
      ≤ (A.v288993 L f).dim) :
    w095652
      (pullback.fst (w461099.w679634 A w573381).w011900
        (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
      (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
        ((w461099.w347473 A w573381).comap
          (pullback.fst (w461099.w679634 A w573381).w011900
            (w719513 (w461099.w679634 A w573381).base L
              (w810483 A w573381 L f))))).w134221.tow129261
      (w461099.w381094 A w573381 hinv (w266125.w026138 w889322 A)).v751272 := by
  have := w947021
  have w170526 : (w461099.w679634 A w573381).v225906 :=
    w180780.w469634 w254445 P A w048444
  have w384708 : ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).v225906 :=
    w619859 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w170526
  have hadm := w432567 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w170526 w384708
    (w461099.w347473 A w573381)
    (w180780.w759994 w254445 P A w048444)
    (w180780.w344590 w254445 P A w048444)
  have w494166 : ∀ x : ↥((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).scheme,
      w900427 ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).ideal x
        ≤ ((((w461099.w679634 A w573381).v288993 L
            (w810483 A w573381 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [w290902 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w170526 x]
    exact w180780.w438046 w254445 P A w048444 _
  exact w822752.w548853 hderiv w254445 hinv P hmono w889322 w912200 hspec
    A (A.v288993 L f) w048444.w644766 w217700.w644766
    (w461099.w679634 A w573381) w170526
    (w180780.w438046 w254445 P A w048444)
    (w682550.w604523 A w573381) L (w810483 A w573381 L f) w384708 w494166 w438205
    (w461099.w347473 A w573381)
    (w180780.w759994 w254445 P A w048444)
    (w180780.w344590 w254445 P A w048444)
    hadm.1 hadm.2 w286657

theorem w437340
    (w254445 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u}) (w223311 : w337546.w859371.{u})
    (hderiv : w367213.{u})
    (w619859 : w108484.{u}) (w290902 : w698680.{u}) (w432567 : w751240.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (w889322 : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (w889322 j) B)
    (w286657 : w496400.{u} P)
    (w763087 : w266125.w217870.{u} P)
    (A : w933046.{u}) (w573381 : A.v225906)
    (L : Type u) [Field L] [CharZero L] (f : A.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst A.w011900 (w719513 A.base L f))]
    (hv' : (A.v288993 L f).v225906)
    (w048444 : w266125.v724991 P A)
    (w217700 : w266125.v724991 P (A.v288993 L f))
    (w438205 :
      ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).dim
        ≤ (A.v288993 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)
        ≫ ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).w011900))
    (w598248 : w217395 (w492116 A w573381 L f hv') ≤ (A.v288993 L f).dim)
    (d : w389887 A.scheme) (d' : w389887 (A.v288993 L f).scheme)
    (hd : w095652 (w461099.w830995 A w573381)
      (w461099.w381094 A w573381 hinv (w266125.w026138 w889322 A)).v751272 d.v751272)
    (hd' : w095652 (w461099.w830995 (A.v288993 L f) hv')
      (w461099.w381094 (A.v288993 L f) hv' hinv
        (w266125.w026138 w889322 (A.v288993 L f))).v751272 d'.v751272) :
    w095652 (pullback.fst A.w011900 (w719513 A.base L f)) d'.v751272 d.v751272 := by
  have hfA : AlgebraicGeometry.Flat (pullback.fst A.w011900 (w719513 A.base L f)) :=
    inferInstance
  have w952480 : (w461099.w679634 A w573381).v225906 :=
    w180780.w469634 w254445 P A w048444
  have w019017 : (w461099.w679634 (A.v288993 L f) hv').v225906 :=
    w180780.w469634 w254445 P (A.v288993 L f) w217700
  have w798361 : ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).v225906 :=
    w619859 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w952480
  have w609872 := w835557 A w573381 L f
  have hfg : AlgebraicGeometry.Flat (w461099.w830995 A w573381) :=
    w461099.w730756 A w573381
  have hsg : AlgebraicGeometry.Surjective (w461099.w830995 A w573381) := (w763087 A w048444).1
  have w189854 : AlgebraicGeometry.Smooth (w461099.w830995 A w573381) :=
    w461099.w340016 A w573381
  have hfg' : AlgebraicGeometry.Flat (w461099.w830995 (A.v288993 L f) hv') :=
    w461099.w730756 (A.v288993 L f) hv'
  have w126464 : AlgebraicGeometry.Surjective (w461099.w830995 (A.v288993 L f) hv') :=
    (w763087 (A.v288993 L f) w217700).1
  have w314537 : AlgebraicGeometry.Smooth (w461099.w830995 (A.v288993 L f) hv') :=
    w461099.w340016 (A.v288993 L f) hv'
  have w520171 : AlgebraicGeometry.Flat (pullback.fst (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))) :=
    w813304 w609872 hfA
  have hfp : AlgebraicGeometry.Flat (w810148 A w573381 L f) :=
    w813304 w609872.flip hfg
  have w217862 : AlgebraicGeometry.Surjective (w810148 A w573381 L f) :=
    w687341 w609872.flip hsg
  have w582799 : AlgebraicGeometry.Smooth (w810148 A w573381 L f) :=
    w670361 w609872.flip w189854
  have w619423 : CategoryTheory.IsPullback
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f) :=
    CategoryTheory.IsPullback.of_hasPullback _ _
  have w133685 := w813304 w619423 hfp
  have w916121 := w687341 w619423 w217862
  have w808078 := w670361 w619423 w582799
  have w193468 := w813304 w619423.flip hfg'
  have w756454 := w687341 w619423.flip w126464
  have w710136 := w670361 w619423.flip w314537
  have hT : w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      = w134973.w616462 ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
        (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f)) :=
    w127365 hderiv A w573381 L f hv'
  have w589318 : (w134973.w616462
      ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
        (w810148 A w573381 L f))).v225906 :=
    @w938805.w223084.w358637 w660186
      ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)) w798361
      (w492116 A w573381 L f hv')
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)
        ≫ ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).w011900)
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      w710136 hqc rfl
  have w933196 : (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
        (w810148 A w573381 L f))).v225906 := by
    rw [hT]
    exact w589318
  have w245832 : ((w461099.w679634 (A.v288993 L f) hv').w430183
      [w461099.w347473 (A.v288993 L f) hv']).v225906 :=
    w689552 (w461099.w679634 (A.v288993 L f) hv')
      w019017 (w461099.w347473 (A.v288993 L f) hv')
      (w180780.w344590 w254445 P (A.v288993 L f) w217700)
  have w587562 := @w938805.w223084.w358637 w660186
    ((w461099.w679634 (A.v288993 L f) hv').w430183
      [w461099.w347473 (A.v288993 L f) hv']) w245832
    (w492116 A w573381 L f hv')
    (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)
      ≫ (w461099.w679634 (A.v288993 L f) hv').w011900)
    (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
    w808078 w933196.w004176 rfl
  have w305174 : w059955
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).w011900
      [(w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))] := w587562.w240350
  have w139238 : AlgebraicGeometry.LocallyOfFiniteType
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).w011900 := w933196.w921582
  have w396242 : w636910
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).base
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).w011900
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).ideal
      (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))).mult
      ((w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
          (w810148 A w573381 L f))) :=
    @w223311 (w461099.w679634 (A.v288993 L f) hv').base inferInstance w019017.charZero
      (w461099.w679634 (A.v288993 L f) hv').scheme
      (w461099.w679634 (A.v288993 L f) hv').w011900 w019017.smooth
      w019017.w921582 (w492116 A w573381 L f hv')
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      w808078 w933196.w921582
      (w461099.w679634 (A.v288993 L f) hv').ideal
      (w461099.w679634 (A.v288993 L f) hv').mult w019017.one_le_mult
      (w461099.w347473 (A.v288993 L f) hv')
      (w180780.w759994 w254445 P (A.v288993 L f) w217700)
  have w632872 := w266125.w006062 hT.symm
    w589318.w921582 w933196.w921582
    ((w461099.w347473 (A.v288993 L f) hv').comap
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
    ((w461099.w347473 (A.v288993 L f) hv').comap
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
    HEq.rfl w396242
  have w029227 := w266125.w525880 hT.symm
    [(w461099.w347473 (A.v288993 L f) hv').comap
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))]
    [(w461099.w347473 (A.v288993 L f) hv').comap
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))]
    HEq.rfl w305174
  have w087399 : ∀ x : ↥((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).scheme,
      w900427 ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)).ideal x
        ≤ ((((w461099.w679634 A w573381).v288993 L
            (w810483 A w573381 L f)).mult : ℕ) : ℕ∞) := by
    intro x
    rw [w290902 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w952480 x]
    exact w180780.w438046 w254445 P A w048444 _
  have w914528 := w432567 (w461099.w679634 A w573381) L (w810483 A w573381 L f) w952480 w798361
    (w461099.w347473 A w573381)
    (w180780.w759994 w254445 P A w048444)
    (w180780.w344590 w254445 P A w048444)
  have hX : w095652
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
        ((w461099.w347473 (A.v288993 L f) hv').comap
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))).w134221.tow129261
      (w461099.w381094 (A.v288993 L f) hv' hinv
        (w266125.w026138 w889322 (A.v288993 L f))).v751272 :=
    @w337546.w754330 w254445 w660186 w006444 w223311 hinv P hmono w889322 B hspec
      (A.v288993 L f) w217700.w644766
      (w461099.w679634 (A.v288993 L f) hv') w019017
      (w180780.w438046 w254445 P (A.v288993 L f) w217700)
      (w682550.w604523 (A.v288993 L f) hv')
      (w461099.w347473 (A.v288993 L f) hv')
      (w180780.w759994 w254445 P (A.v288993 L f) w217700)
      (w180780.w344590 w254445 P (A.v288993 L f) w217700)
      (w492116 A w573381 L f hv')
      (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      w808078 w133685 w916121 w933196 w598248
      ((w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
      w396242 w305174
  have w597482 : w095652
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        (w134973.w616462 ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
          (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
        ((w461099.w347473 (A.v288993 L f) hv').comap
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))).w134221.tow129261
      (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
        ((w461099.w347473 A w573381).comap
          (pullback.fst (w461099.w679634 A w573381).w011900
            (w719513 (w461099.w679634 A w573381).base L
              (w810483 A w573381 L f))))).w134221.tow129261 :=
    @w337546.w754330 w254445 w660186 w006444 w223311 hinv P hmono w889322 B hspec
      (A.v288993 L f) w217700.w644766
      ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f)) w798361 w087399 w438205
      ((w461099.w347473 A w573381).comap
        (pullback.fst (w461099.w679634 A w573381).w011900
          (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f))))
      w914528.1 w914528.2
      (w492116 A w573381 L f hv')
      (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
      w710136 w193468 w756454 w589318 w598248
      ((w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
      w632872 w029227
  have w206483 : (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        (w134973.w616462 ((w461099.w679634 A w573381).v288993 L (w810483 A w573381 L f))
          (pullback.snd (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
        ((w461099.w347473 (A.v288993 L f) hv').comap
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))).w134221.tow129261
      = (w302673.w172145 hinv (A.v288993 L f) (fun S' _ i => w889322 i S')
        (w134973.w616462 (w461099.w679634 (A.v288993 L f) hv')
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))
        ((w461099.w347473 (A.v288993 L f) hv').comap
          (pullback.fst (w461099.w830995 (A.v288993 L f) hv')
            (w810148 A w573381 L f)))).w134221.tow129261 :=
    eq_of_heq (w266125.w859951 hinv (A.v288993 L f)
      (fun S' _ i => w889322 i S') hT.symm
      ((w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
      ((w461099.w347473 (A.v288993 L f) hv').comap
        (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f)))
      HEq.rfl)
  have hY := w597482.w655063 w206483
  have w512847 := w188440 hderiv w254445 hinv P hmono w889322 B hspec w286657
    w619859 w290902 w432567 A w573381 L f w520171 w048444 w217700 w438205
  exact w744257 (pullback.fst A.w011900 (w719513 A.base L f))
    (w461099.w830995 A w573381) (w461099.w830995 (A.v288993 L f) hv')
    (w810148 A w573381 L f)
    (pullback.fst (w461099.w679634 A w573381).w011900
      (w719513 (w461099.w679634 A w573381).base L (w810483 A w573381 L f)))
    (pullback.fst (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
    (pullback.snd (w461099.w830995 (A.v288993 L f) hv') (w810148 A w573381 L f))
    hfA w133685 hfg' w916121 w126464 pullback.condition w609872.w.symm
    _ _ _ _ _ _ hX hY w512847 hd hd'

private theorem w958181
    (hinv : w863653.{u}) (w889322 : ℕ → w015599.{u})
    {T₁ T₂ : w933046.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.v225906) (hv₂ : T₂.v225906) (d : w389887 T₁.scheme)
    {Z : Scheme.{u}} (ψ : T₁.scheme ⟶ Z) (ψ' : T₂.scheme ⟶ Z) (hψ : HEq ψ ψ')
    (w : w129261 Z)
    (w854758 : ∀ e : w389887 T₂.scheme,
      w095652 (w461099.w830995 T₂ hv₂)
          (w461099.w381094 T₂ hv₂ hinv
            (w266125.w026138 w889322 T₂)).v751272 e.v751272 →
        w095652 ψ' e.v751272 w)
    (hd : w095652 (w461099.w830995 T₁ hv₁)
      (w461099.w381094 T₁ hv₁ hinv
        (w266125.w026138 w889322 T₁)).v751272 d.v751272) :
    w095652 ψ d.v751272 w := by
  subst hT
  have w100110 : ψ = ψ' := eq_of_heq hψ
  subst w100110
  exact w854758 d hd

theorem w633888
    (w254445 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u}) (w223311 : w337546.w859371.{u})
    (hderiv : w367213.{u})
    (w619859 : w108484.{u}) (w290902 : w698680.{u}) (w432567 : w751240.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (w889322 : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (w889322 j) B)
    (w286657 : w496400.{u} P)
    (w827350 : w266125.w309387 hinv P w889322)
    (w424745 : w266125.w189318 hinv P w889322)
    (w763087 : w266125.w217870.{u} P)
    (htv : w266125.w661394.{u})
    (htm : w266125.w713490.{u})
    (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f))]
    (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E')
    (hV' : ((T.v288993 L f).w430183 E').v225906)
    (hP' : P ((T.v288993 L f).w430183 E').dim)
    (w438205 :
      ((w461099.w679634 (w302673.v064459 T) (htv T hV)).v288993 L
          (w810483 (w302673.v064459 T) (htv T hV) L (w513796 T L f))).dim
        ≤ (T.v288993 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (w461099.w830995 ((w302673.v064459 T).v288993 L (w513796 T L f))
            (w619859 (w302673.v064459 T) L (w513796 T L f) (htv T hV)))
          (w810148 (w302673.v064459 T) (htv T hV) L (w513796 T L f))
        ≫ ((w461099.w679634 (w302673.v064459 T) (htv T hV)).v288993 L
            (w810483 (w302673.v064459 T) (htv T hV) L (w513796 T L f))).w011900))
    (w598248 : w217395
        (w492116 (w302673.v064459 T) (htv T hV) L (w513796 T L f)
          (w619859 (w302673.v064459 T) L (w513796 T L f) (htv T hV)))
      ≤ (T.v288993 L f).dim) :
    w095652 (pullback.fst T.w011900 (w719513 T.base L f))
      (w266125.w871997 hinv w889322 ((T.v288993 L f).w430183 E')).tow129261
      (w266125.w871997 hinv w889322 T).tow129261 := by
  have w472461 : ∀ y : ↥(T.v288993 L f).scheme,
      w900427 (T.v288993 L f).ideal y
        = w900427 T.ideal ((pullback.fst T.w011900 (w719513 T.base L f)) y) :=
    w290902 T L f hV
  have w955860 : ∀ x : ↥((T.v288993 L f).w430183 E').scheme,
      w900427 ((T.v288993 L f).w430183 E').ideal x
        ≤ ((((T.v288993 L f).w430183 E').mult : ℕ) : ℕ∞) := by
    intro x
    exact (w472461 x).le.trans (hO _)
  by_cases hemp : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)
  · have h1 : (w266125.w871997 hinv w889322 T).length = 0 :=
      w266125.w816527 hinv P w889322 T hV hP hO hemp
    have w925380 : w185976 ((T.v288993 L f).w430183 E').ideal
        ((T.v288993 L f).w430183 E').mult = ∅ :=
      w059371 T L f w472461 hemp
    have h2 : (w266125.w871997 hinv w889322
        ((T.v288993 L f).w430183 E')).length = 0 :=
      w266125.w816527 hinv P w889322
        ((T.v288993 L f).w430183 E') hV' hP' w955860 w925380
    exact w095652.w991559
      (pullback.fst T.w011900 (w719513 T.base L f))
      (w266125.w871997 hinv w889322 ((T.v288993 L f).w430183 E')).tow129261
      (w266125.w871997 hinv w889322 T).tow129261 h2 h1
  · have w497695 : w266125.v724991 P T :=
      ⟨hP, hO, Set.nonempty_iff_ne_empty.mpr hemp, hV⟩
    have w999576 : w266125.v724991 P ((T.v288993 L f).w430183 E') := by
      have w820261 := w564957 T L f
      refine ⟨hP', w955860, ?_, hV'⟩
      by_contra hcon
      exact hemp (w816973
        (pullback.fst T.w011900 (w719513 T.base L f)) T.ideal T.mult
        (Set.not_nonempty_iff_eq_empty.mp hcon))
    obtain ⟨d, hd, w137697⟩ :=
      w266125.w541448 w827350 w424745 htv htm T w497695
    obtain ⟨d', hd', w563752⟩ :=
      w266125.w541448 w827350 w424745 htv htm
        ((T.v288993 L f).w430183 E') w999576
    rw [w137697, w563752]
    have hT : w302673.v064459 ((T.v288993 L f).w430183 E')
        = (w302673.v064459 T).v288993 L (w513796 T L f) :=
      w906919 T L f E' hE
    have w947021 : AlgebraicGeometry.Flat
        (pullback.fst (w302673.v064459 T).w011900
          (w719513 (w302673.v064459 T).base L (w513796 T L f))) :=
      inferInstanceAs
        (AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f)))
    have w384198 : w266125.v724991 P
        ((w302673.v064459 T).v288993 L (w513796 T L f)) := by
      rw [← hT]
      exact w999576.w270318 htv
    refine w958181 hinv w889322 hT ((w999576.w270318 htv).valid)
      (w619859 (w302673.v064459 T) L (w513796 T L f) (htv T hV)) d'
      (pullback.fst T.w011900 (w719513 T.base L f))
      (pullback.fst T.w011900 (w719513 T.base L f)) HEq.rfl d.v751272 ?_ hd'
    intro e he
    exact w437340 w254445 w660186 w006444 w223311 hderiv w619859 w290902 w432567 hinv P
      hmono w889322 B hspec w286657 w763087 (w302673.v064459 T) (htv T hV) L (w513796 T L f)
      (w619859 (w302673.v064459 T) L (w513796 T L f) (htv T hV))
      (w497695.w270318 htv) w384198 w438205 hqc w598248 d e hd he

theorem w258805
    (w254445 : _root_.w947660.w309387.{u}) (w660186 : w938805.w223084.{u})
    (w006444 : w337546.w234254.{u}) (w223311 : w337546.w859371.{u})
    (hderiv : w367213.{u})
    (w619859 : w108484.{u}) (w290902 : w698680.{u}) (w432567 : w751240.{u})
    (hinv : w863653.{u}) (P : ℕ → Prop) (hmono : ∀ a b : ℕ, a ≤ b → P b → P a)
    (w889322 : ℕ → w015599.{u}) (B : w015599.{u})
    (hspec : ∀ j : ℕ, w883508 P j (w889322 j) B)
    (w286657 : w496400.{u} P)
    (w827350 : w266125.w309387 hinv P w889322)
    (w641150 : w266125.w846678 hinv P w889322 B)
    (T : w933046.{u}) (hV : T.v225906) (hP : P T.dim)
    (hO : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (L : Type u) [Field L] [CharZero L] (f : T.base →+* L)
    [AlgebraicGeometry.Flat (pullback.fst T.w011900 (w719513 T.base L f))]
    (E' : List (T.v288993 L f).scheme.IdealSheafData)
    (hE : w933046.w189128 (T.v288993 L f).boundary E')
    (hV' : ((T.v288993 L f).w430183 E').v225906)
    (hP' : P ((T.v288993 L f).w430183 E').dim)
    (w438205 :
      ((w461099.w679634 (w302673.v064459 T)
            (w266125.w982176 w641150 T hV)).v288993 L
          (w810483 (w302673.v064459 T)
            (w266125.w982176 w641150 T hV) L (w513796 T L f))).dim
        ≤ (T.v288993 L f).dim)
    (hqc : AlgebraicGeometry.QuasiCompact
      (pullback.snd
          (w461099.w830995 ((w302673.v064459 T).v288993 L (w513796 T L f))
            (w619859 (w302673.v064459 T) L (w513796 T L f)
              (w266125.w982176 w641150 T hV)))
          (w810148 (w302673.v064459 T)
            (w266125.w982176 w641150 T hV) L (w513796 T L f))
        ≫ ((w461099.w679634 (w302673.v064459 T)
              (w266125.w982176 w641150 T hV)).v288993 L
            (w810483 (w302673.v064459 T)
              (w266125.w982176 w641150 T hV) L
              (w513796 T L f))).w011900))
    (w598248 : w217395
        (w492116 (w302673.v064459 T)
          (w266125.w982176 w641150 T hV) L (w513796 T L f)
          (w619859 (w302673.v064459 T) L (w513796 T L f)
            (w266125.w982176 w641150 T hV)))
      ≤ (T.v288993 L f).dim) :
    w095652 (pullback.fst T.w011900 (w719513 T.base L f))
      (w266125.w871997 hinv w889322 ((T.v288993 L f).w430183 E')).tow129261
      (w266125.w871997 hinv w889322 T).tow129261 := by
  exact w633888 w254445 w660186 w006444 w223311 hderiv w619859 w290902 w432567 hinv P hmono
    w889322 B hspec w286657 w827350 (w266125.w616180 w641150)
    (w266125.w152129 w641150)
    (w266125.w982176 w641150)
    (w266125.w008044 w641150)
    T hV hP hO L f E' hE hV' hP' w438205 hqc w598248

end w894219

end w947660

end
