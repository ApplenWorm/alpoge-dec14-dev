import Mathlib
import R.M73586
import R.M98547
import R.M66304
import R.M97060
import R.M62918
import R.M29553
import R.M99909
import R.M10459
import R.M23363
import R.M91027
import R.M17238
import R.M96559
import R.M88987
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

namespace w947660

structure w309387 : Prop where
  w417066 :
    ∀ (k : Type u) [Field k] [CharZero k] {P P₁ : Scheme.{u}}
      (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
      [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.IsLocallyNoetherian P₁]
      (π : P₁ ⟶ P) [AlgebraicGeometry.LocallyOfFiniteType (π ≫ p)]
      (Z : P.IdealSheafData) (E : List P.IdealSheafData),
      w537593 p Z E → w718279 π Z →
      ∀ (A : P.IdealSheafData) (A₁ : P₁.IdealSheafData) (μ : ℕ), 1 ≤ μ →
        (∀ x : ↥P, w900427 A x ≤ (μ : ℕ∞)) →
        (Z.support : Set ↥P) ⊆ w185976 A μ →
        w642662 π Z ^ μ * A₁ = A.comap π →
        ∀ H : P.IdealSheafData, w636910 k p A μ H →
          w636910 k (π ≫ p) A₁ μ (w138317 π Z H)
  w083265 :
    ∀ {X X₁ : Scheme.{u}} (π : X₁ ⟶ X) (Z : X.IdealSheafData), w718279 π Z →
      ∀ (A : X.IdealSheafData) (A₁ : X₁.IdealSheafData) (μ : ℕ),
        w642662 π Z ^ μ * A₁ = A.comap π →
        (Z.support : Set ↥X) ⊆ w185976 A μ →
        w185976 A₁ μ ⊆ (⇑π.base) ⁻¹' w185976 A μ
  w653031 :
    ∀ T : w933046.{u}, T.v225906 → ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length →
      w217395 (s.tow129261.v482225 i) ≤ T.dim
  w943460 :
    ∀ (T : w933046.{u}) (w573381 : T.v225906),
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∃ D : w302673.w308291 T,
        w302673.w780449 T D w573381.w921582
          (w461099.w029786 T w573381) (w461099.w821039 T)
  w582782 :
    ∀ (k : Type u) [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.Smooth p] (Z H : P.IdealSheafData) (N : List P.IdealSheafData),
      AlgebraicGeometry.Smooth (Z.subschemeι ≫ p) →
      w059955 p (H :: N) → w537593 p Z N → H ≤ Z →
      w537593 p Z (H :: N)
  w295505 :
    ∀ (T : w933046.{u}), T.v225906 → ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length →
      (T.v538031 s i).v225906
  w192199 :
    ∀ (T : w933046.{u}), T.v225906 →
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      ∀ (s : T.v623521) (i : ℕ), i ≤ s.tow129261.length →
        ∀ x : ↥(s.tow129261.v482225 i), w900427 (s.ideal i) x ≤ (T.mult : ℕ∞)
  w604523 :
    ∀ (T : w933046.{u}) (w573381 : T.v225906),
      w217395 (w461099.w679634 T w573381).scheme ≤ T.dim
  w747064 :
    ∀ (T : w933046.{u}) (w573381 : T.v225906),
      (∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞)) →
      w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
        (w461099.w029786 T w573381) (w461099.w821039 T) →
      (w461099.w679634 T w573381).v225906
  w506921 :
    ∀ (T : w933046.{u}) (w573381 : T.v225906),
      w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
        (w461099.w029786 T w573381) (w461099.w821039 T) →
      ∀ [AlgebraicGeometry.LocallyOfFiniteType (w461099.w679634 T w573381).w011900],
        w636910 (w461099.w679634 T w573381).base
          (w461099.w679634 T w573381).w011900
          (w461099.w679634 T w573381).ideal (w461099.w821039 T)
          (w461099.w347473 T w573381)
  w668150 :
    ∀ (T : w933046.{u}) (w573381 : T.v225906),
      w302673.w780449 T (w461099.w616451 T w573381) w573381.w921582
        (w461099.w029786 T w573381) (w461099.w821039 T) →
      w059955 (w461099.w679634 T w573381).w011900
        [w461099.w347473 T w573381]
  w953772 : w028962.{u}

theorem w309387.w737726 (hf : w309387.{u}) {S : w933046.{u}} (w573381 : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    w217395 (s.obj i) ≤ S.dim :=
  hf.w653031 S w573381 s.w134221 i (by simpa using hi)

theorem w309387.w499026 (hf : w309387.{u}) {T S : w933046.{u}} (w573381 : S.v225906)
    (s : w519411 S.w011900 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.w011900))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) (hdim : S.dim ≤ T.dim) :
    (w461099.w187242 S s hft extra keep).dim ≤ T.dim :=
  le_trans (hf.w737726 w573381 s s.length le_rfl) hdim

private theorem w560217 {k : Type u} [Field k] {X : Scheme.{u}}
    {p q : X ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType q] (h : p = q) {A : X.IdealSheafData} {m : ℕ}
    {H : X.IdealSheafData} (hH : w636910 k p A m H) :
    w636910 k q A m H := by
  subst h
  exact hH

theorem w309387.w688682 (hf : w309387.{u}) {T : w933046.{u}}
    (w573381 : T.v225906) (w472461 : ∀ x : ↥T.scheme, w900427 T.ideal x ≤ (T.mult : ℕ∞))
    (s : T.v623521) (i : ℕ) (hi : i < s.tow129261.length)
    [AlgebraicGeometry.LocallyOfFiniteType (s.w468724 i)]
    [AlgebraicGeometry.LocallyOfFiniteType (s.w468724 (i + 1))]
    (H : (s.tow129261.v482225 i).IdealSheafData)
    (hH : w636910 T.base (s.w468724 i) (s.ideal i) T.mult H) :
    w636910 T.base (s.w468724 (i + 1)) (s.ideal (i + 1)) T.mult
      (w138317 (s.tow129261.w058096 i) (s.tow129261.center i) H) := by
  have hi' : i ≤ s.tow129261.length := le_of_lt hi
  have w731994 := hf.w295505 T w573381 s i hi'
  have w409750 := hf.w295505 T w573381 s (i + 1) hi
  have : CharZero T.base := w573381.charZero
  have : AlgebraicGeometry.Smooth (s.w468724 i) := w731994.smooth
  have hno : AlgebraicGeometry.IsNoetherian (s.tow129261.v482225 (i + 1)) := w409750.v980632
  have : AlgebraicGeometry.IsLocallyNoetherian (s.tow129261.v482225 (i + 1)) := inferInstance
  have : AlgebraicGeometry.LocallyOfFiniteType
      (s.tow129261.w058096 i ≫ s.w468724 i) := by
    rw [← w570236.w053102]
    infer_instance
  have w937731 : w537593 (s.w468724 i) (s.tow129261.center i) (s.boundary i) := by
    rw [w570236.w636240]
    exact s.w164846 i hi
  have key := hf.w417066 T.base (s.w468724 i)
    (s.tow129261.w058096 i) (s.tow129261.center i) (s.boundary i) w937731
    (s.tow129261.w836267 i hi) (s.ideal i) (s.ideal (i + 1)) T.mult
    w573381.one_le_mult (hf.w192199 T w573381 w472461 s i hi') (s.w425098 i hi)
    (s.w723795 i hi) H hH
  exact w560217 (w570236.w053102 s i).symm key

theorem w309387.w605693 (hf : w309387.{u}) {T : w933046.{u}}
    (s : T.v623521) (i : ℕ) (hi : i < s.tow129261.length)
    [AlgebraicGeometry.Smooth (s.w468724 i)]
    (H : (s.tow129261.v482225 i).IdealSheafData)
    (N : List (s.tow129261.v482225 i).IdealSheafData)
    (w937731 : w059955 (s.w468724 i) (H :: N))
    (w799734 : w537593 (s.w468724 i) (s.tow129261.center i) N)
    (w523757 : H ≤ s.tow129261.center i) :
    w537593 (s.w468724 i) (s.tow129261.center i) (H :: N) := by
  have w387345 : AlgebraicGeometry.Smooth
      ((s.tow129261.center i).subschemeι ≫ s.w468724 i) := by
    rw [w570236.w636240]
    exact s.w402044 i hi
  exact hf.w582782 T.base (s.w468724 i) (s.tow129261.center i) H N w387345 w937731 w799734 w523757

theorem w159431 {k : Type u} [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    (Z J : P.IdealSheafData)
    (w512847 : AlgebraicGeometry.Smooth (Z.subschemeι ≫ p))
    (hsupp : (Z.support : Set ↥P) ⊆ (J.support : Set ↥P)) :
    J ≤ Z := by
  have hZ' : Scheme.IdealSheafData.vanishingIdeal Z.support = Z :=
    w938103 p Z w512847
  have hle : Z.support ≤ J.support := SetLike.coe_subset_coe.mp hsupp
  have w783857 := Scheme.IdealSheafData.gc (X := P) J Z.support
  have h2 : J ≤ Scheme.IdealSheafData.vanishingIdeal Z.support := w783857.mp hle
  rw [hZ'] at h2
  exact h2

theorem w309387.w332882 (hf : w309387.{u}) {T : w933046.{u}}
    (w573381 : T.v225906) (s : T.v623521) (i : ℕ) (hi : i < s.tow129261.length)
    (J : (s.tow129261.v482225 i).IdealSheafData)
    (hsupp : ((s.tow129261.center i).support : Set ↥(s.tow129261.v482225 i))
      ⊆ (J.support : Set ↥(s.tow129261.v482225 i))) :
    J ≤ s.tow129261.center i := by
  have : CharZero T.base := w573381.charZero
  have w387345 : AlgebraicGeometry.Smooth (s.w468724 i) :=
    (hf.w295505 T w573381 s i (le_of_lt hi)).smooth
  have hc : AlgebraicGeometry.Smooth
      ((s.tow129261.center i).subschemeι ≫ s.w468724 i) := by
    rw [w570236.w636240]
    exact s.w402044 i hi
  exact w159431 (s.w468724 i) (s.tow129261.center i) J hc hsupp

theorem w309387.w230085 (hf : w309387.{u}) {T : w933046.{u}}
    (w573381 : T.v225906) (s : T.v623521) : w076838 s := by
  intro i hi
  exact fun J hsupp => hf.w332882 w573381 s i hi J hsupp

theorem w309387.w112800 (hf : w309387.{u}) {S : w933046.{u}}
    (w573381 : S.v225906) (u : w519411 S.w011900 S.ideal S.mult S.boundary) :
    w076838 u.w134221 :=
  hf.w230085 w573381 u.w134221

end w947660
