import Mathlib
import R.M25534
import R.M61719
import R.M97060
import R.M29553
import R.M55916
import R.M04576
import R.M40628
import R.M99909
import R.M10459
import R.M23363
import R.M91027
import R.M28420
import R.M91976
import R.M69294
import R.M49351
import R.M17238
import R.M97270
import R.M29989
import R.M96559
import R.M35643
import R.M47130
import R.M62695
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w095652.v200337 {X' X : Scheme.{u}} {g g' : X' ⟶ X}
    {t : w129261 X'} {s : w129261 X} (h : w095652 g t s) (hg : g = g') :
    w095652 g' t s := by
  subst hg
  exact h

theorem w095652.w655063 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t t' : w129261 X'} {s : w129261 X} (h : w095652 g t s) (ht : t = t') :
    w095652 g t' s := by
  subst ht
  exact h

theorem w095652.w054285 {X' X : Scheme.{u}} {g : X' ⟶ X}
    {t : w129261 X'} {s s' : w129261 X} (h : w095652 g t s) (hs : s = s') :
    w095652 g t s' := by
  subst hs
  exact h

theorem w095652.v340969 {Q Y X : Scheme.{u}} {φ : Q ⟶ Y} {h : Y ⟶ X}
    [AlgebraicGeometry.Flat φ] [AlgebraicGeometry.Flat h]
    {u : w129261 Q} {s : w129261 X}
    (hu : w095652 (φ ≫ h) u s) :
    w095652 φ u (s.w254409 h) := by
  have ht : w095652 h (s.w254409 h) s :=
    w804897 s h
  have hw : w095652 φ ((s.w254409 h).w254409 φ) (s.w254409 h) :=
    w804897 (s.w254409 h) φ
  have hwc : w095652 (φ ≫ h) ((s.w254409 h).w254409 φ) s := hw.comp ht
  exact hw.w548173 (hwc.v633342 hu)

theorem w718677 {X Y : Scheme.{u}} (f : X ⟶ Y)
    [AlgebraicGeometry.Surjective f] (J : Y.IdealSheafData) :
    J.comap f ≠ ⊤ ↔ J ≠ ⊤ := by
  have hsurj : Function.Surjective f.base := AlgebraicGeometry.Surjective.surj
  have htop : (⊤ : Y.IdealSheafData).comap f = ⊤ := by simp
  have hpre : ((J.comap f).support : Set ↥X) = f.base ⁻¹' ((J.support : Set ↥Y)) := by simp
  have hbot : J.support = ⊥ → J = ⊤ := by simp
  constructor
  · intro h w513829
    apply h
    rw [w513829, htop]
  · intro w513829 h
    apply w513829
    apply hbot
    apply SetLike.ext'
    have hsupp : ((J.support : Set ↥Y)) = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty]
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := hsurj y
      have hx : x ∈ ((J.comap f).support : Set ↥X) := by
        rw [hpre]
        exact Set.mem_preimage.mpr hy
      rw [h] at hx
      simp at hx
    simpa using hsupp

namespace w266125

theorem w006062 {T₁ T₂ : w933046.{u}} (hT : T₁ = T₂)
    (w116761 : AlgebraicGeometry.LocallyOfFiniteType T₁.w011900)
    (w230183 : AlgebraicGeometry.LocallyOfFiniteType T₂.w011900)
    (H₁ : T₁.scheme.IdealSheafData) (H₂ : T₂.scheme.IdealSheafData) (hH : HEq H₁ H₂)
    (h : haveI := w230183;
      w636910 T₂.base T₂.w011900 T₂.ideal T₂.mult H₂) :
    haveI := w116761;
      w636910 T₁.base T₁.w011900 T₁.ideal T₁.mult H₁ := by
  subst hT
  have w528251 : H₁ = H₂ := eq_of_heq hH
  subst w528251
  exact h

theorem w525880 {T₁ T₂ : w933046.{u}} (hT : T₁ = T₂)
    (L₁ : List T₁.scheme.IdealSheafData) (L₂ : List T₂.scheme.IdealSheafData) (hL : HEq L₁ L₂)
    (h : w059955 T₂.w011900 L₂) :
    w059955 T₁.w011900 L₁ := by
  subst hT
  have w649543 : L₁ = L₂ := eq_of_heq hL
  subst w649543
  exact h

theorem w444160 (T : w933046.{u}) (w573381 : T.v225906) {Y : Scheme.{u}}
    (h : Y ⟶ T.scheme) [AlgebraicGeometry.Smooth h]
    (hemp : w185976 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    w185976 (T.ideal.comap h) T.mult = (∅ : Set ↥Y) := by
  have hcz : CharZero T.base := by
    cases w573381
    assumption
  have w387345 : AlgebraicGeometry.Smooth T.w011900 := by
    cases w573381
    assumption
  rw [w193103 T.base T.w011900 h T.ideal T.mult, hemp, Set.preimage_empty]

private theorem w499026 (w254445 : _root_.w947660.w309387.{u})
    (S : w933046.{u}) (hV : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (w461099.w187242 S s hft extra keep).dim ≤ S.dim :=
  w254445.w653031 S hV s.w134221 s.length le_rfl

private theorem w260027 (w254445 : _root_.w947660.w309387.{u})
    (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) (T₁ T₂ : w933046.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : w933046.{u}) (hV : S.v225906) (hS : S.dim ≤ T₁.dim)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep w514083 : ℕ) :
    w302673.w562648 hinv T₁ (w026138 A T₁) S s extra keep w514083 =
      w302673.w562648 hinv T₂ (w026138 A T₂) S s extra keep w514083 := by
  by_cases hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900)
  · have h1 : (w461099.w187242 S s hft extra keep).dim ≤ T₁.dim :=
      le_trans (w499026 w254445 S hV s hft extra keep) hS
    exact (w461099.w960554 hinv T₁ (w026138 A T₁) S s extra keep w514083
        hft h1).trans
      (w461099.w960554 hinv T₂ (w026138 A T₂) S s extra keep w514083
        hft (le_trans h1 hdim)).symm
  · exact (w461099.w706043 hinv T₁ (w026138 A T₁) S s extra
        keep w514083 hft).trans
      (w461099.w706043 hinv T₂ (w026138 A T₂) S s extra
        keep w514083 hft).symm

private theorem w679975 (w254445 : _root_.w947660.w309387.{u})
    (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) (T₁ T₂ : w933046.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : w933046.{u}) (hV : S.v225906) (hS : S.dim ≤ T₁.dim) (j : ℕ) :
    w302673.w080757 hinv T₁ (w026138 A T₁) S j =
      w302673.w080757 hinv T₂ (w026138 A T₂) S j := by
  induction j with
  | zero =>
    rw [w461099.w065790 hinv T₁ (w026138 A T₁) S,
      w461099.w065790 hinv T₂ (w026138 A T₂) S]
  | succ n ih =>
    rw [w461099.w526323 hinv T₁ (w026138 A T₁) S n,
      w461099.w526323 hinv T₂ (w026138 A T₂) S n, ih]
    exact w260027 w254445 hinv A T₁ T₂ hdim S hV hS
      (w302673.w080757 hinv T₂ (w026138 A T₂) S n) [] 0 n

theorem w048001 (w254445 : _root_.w947660.w309387.{u})
    (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) (T₁ T₂ : w933046.{u}) (hdim : T₁.dim ≤ T₂.dim)
    (S : w933046.{u}) (hV : S.v225906) (hS : S.dim ≤ T₁.dim)
    (H : S.scheme.IdealSheafData) :
    w302673.w172145 hinv T₁ (w026138 A T₁) S H =
      w302673.w172145 hinv T₂ (w026138 A T₂) S H := by
  rw [w461099.w227931 hinv T₁ (w026138 A T₁) S H,
    w461099.w227931 hinv T₂ (w026138 A T₂) S H,
    w679975 w254445 hinv A T₁ T₂ hdim S hV hS S.boundary.length]
  exact w260027 w254445 hinv A T₁ T₂ hdim S hV hS _ _ S.boundary.length 0

theorem w859951 (hinv : w863653.{u}) (T : w933046.{u})
    (rc : (S : w933046.{u}) → S.dim ≤ T.dim → ℕ → S.v623521)
    {S₁ S₂ : w933046.{u}} (hS : S₁ = S₂)
    (H₁ : S₁.scheme.IdealSheafData) (H₂ : S₂.scheme.IdealSheafData) (hH : HEq H₁ H₂) :
    HEq (w302673.w172145 hinv T rc S₁ H₁).w134221.tow129261
      (w302673.w172145 hinv T rc S₂ H₂).w134221.tow129261 := by
  subst hS
  have w528251 : H₁ = H₂ := eq_of_heq hH
  subst w528251
  exact HEq.refl _

def w189318 (hinv : w863653.{u}) (P : ℕ → Prop)
    (A : ℕ → w015599.{u}) : Prop :=
  ∀ (T : w933046.{u}) (h : v724991 P T) (d : w389887 T.scheme),
    w095652 (w461099.w830995 T h.valid)
        (w461099.w381094 T h.valid hinv (w026138 A T)).v751272 d.v751272 →
      d.w817765 T.w011900 T.ideal T.mult T.boundary

def w217870 (P : ℕ → Prop) : Prop :=
  ∀ (T : w933046.{u}) (h : v724991 P T),
    AlgebraicGeometry.Surjective (w461099.w830995 T h.valid) ∧
      AlgebraicGeometry.Flat (w461099.w830995 T h.valid)

def w661394 : Prop :=
  ∀ T : w933046.{u}, T.v225906 → (w302673.v064459 T).v225906

def w713490 : Prop :=
  ∀ (T : w933046.{u}), T.v225906 → ∀ d : w389887 T.scheme,
    d.w817765 T.w011900 T.ideal T.mult (w302673.v064459 T).boundary →
      d.w817765 T.w011900 T.ideal T.mult T.boundary

theorem w616180 {hinv : w863653.{u}} {P : ℕ → Prop}
    {A : ℕ → w015599.{u}} {B : w015599.{u}}
    (hd : w846678 hinv P A B) : w189318 hinv P A := by
  intro T h d hpb
  have hm : d.w817765 T.w011900 (w461099.w029786 T h.valid)
      (w461099.w821039 T) T.boundary := hd.w729752 T h d hpb
  exact ((w332886 hinv P A B hd T h d).1).mpr hm

theorem w152129 {hinv : w863653.{u}} {P : ℕ → Prop}
    {A : ℕ → w015599.{u}} {B : w015599.{u}}
    (hd : w846678 hinv P A B) : w217870.{u} P := by
  intro T h
  exact ⟨hd.w283586 T h, hd.w477501 T h⟩

theorem w982176 {hinv : w863653.{u}} {P : ℕ → Prop}
    {A : ℕ → w015599.{u}} {B : w015599.{u}}
    (hd : w846678 hinv P A B) : w661394.{u} := by
  intro T hT
  exact hd.w264942 T hT

theorem w008044 {hinv : w863653.{u}} {P : ℕ → Prop}
    {A : ℕ → w015599.{u}} {B : w015599.{u}}
    (hd : w846678 hinv P A B) : w713490.{u} := by
  intro T w573381 d hm
  exact hd.w590095 T w573381 d T.ideal T.mult hm

theorem v724991.w270318 {P : ℕ → Prop} {T : w933046.{u}} (h : v724991 P T)
    (htv : w661394.{u}) : v724991 P (w302673.v064459 T) := by
  refine ⟨?_, ?_, ?_, htv T h.valid⟩
  · exact h.w644766
  · exact h.w916535
  · exact h.w518603

theorem w541448 {hinv : w863653.{u}} {P : ℕ → Prop}
    {A : ℕ → w015599.{u}} (w254445 : w309387 hinv P A)
    (hdesc : w189318 hinv P A) (htv : w661394.{u}) (htm : w713490.{u})
    (T : w933046.{u}) (h : v724991 P T) :
    ∃ d : w389887 T.scheme,
      w095652
          (w461099.w830995 (w302673.v064459 T) (h.w270318 htv).valid)
          (w461099.w381094 (w302673.v064459 T) (h.w270318 htv).valid hinv
            (w026138 A (w302673.v064459 T))).v751272 d.v751272 ∧
        (w871997 hinv A T).tow129261 = d.v751272 := by
  obtain ⟨d0, w579870⟩ := w254445.w833226 (w302673.v064459 T) (h.w270318 htv)
  obtain ⟨d, w465964⟩ :=
    w461099.w515469
      (T := w302673.v064459 T)
      (S := w461099.w679634 (w302673.v064459 T) (h.w270318 htv).valid)
      (w461099.w830995 (w302673.v064459 T) (h.w270318 htv).valid)
      (w461099.w381094 (w302673.v064459 T) (h.w270318 htv).valid hinv
        (w026138 A (w302673.v064459 T)))
      ⟨d0, w579870⟩
  have hpb : w095652
      (w461099.w830995 (w302673.v064459 T) (h.w270318 htv).valid)
      (w461099.w381094 (w302673.v064459 T) (h.w270318 htv).valid hinv
        (w026138 A (w302673.v064459 T))).v751272 d.v751272 :=
    w461099.w900510 _ _ w465964
  have hm0 : d.w817765 (w302673.v064459 T).w011900 (w302673.v064459 T).ideal
      (w302673.v064459 T).mult (w302673.v064459 T).boundary :=
    hdesc (w302673.v064459 T) (h.w270318 htv) d hpb
  have hm : d.w817765 T.w011900 T.ideal T.mult T.boundary := htm T h.valid d hm0
  refine ⟨d, hpb, ?_⟩
  rw [w232290,
    w461099.w488186 hinv T (w026138 A T) h.valid h.w475139
      (h.w270318 htv).valid d w465964]
  exact w461099.w279951 T d hm

theorem w828855 (hinv : w863653.{u})
    (A : ℕ → w015599.{u}) {T₁ T₂ : w933046.{u}} (hT : T₁ = T₂)
    (hv₁ : T₁.v225906) (hv₂ : T₂.v225906) (d : w389887 T₁.scheme) {Z : Scheme.{u}}
    (ψ : T₂.scheme ⟶ Z) (w : w129261 Z)
    (w854758 : ∀ e : w389887 T₂.scheme,
      w095652 (w461099.w830995 T₂ hv₂)
          (w461099.w381094 T₂ hv₂ hinv (w026138 A T₂)).v751272 e.v751272 →
        w095652 ψ e.v751272 w)
    (hd : w095652 (w461099.w830995 T₁ hv₁)
      (w461099.w381094 T₁ hv₁ hinv (w026138 A T₁)).v751272 d.v751272) :
    w095652 (eqToHom (congrArg w933046.scheme hT) ≫ ψ) d.v751272 w := by
  cases hT
  have h : w095652 ψ d.v751272 w := w854758 d hd
  refine h.v200337 ?_
  simp

end w266125

end w947660

end
