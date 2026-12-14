import Mathlib
import R.M66304
import R.M28711
import R.M82921
import R.M97060
import R.M62918
import R.M29553
import R.M29073
import R.M99909
import R.M80962
import R.M88869
import R.M91027
import R.M91976
import R.M17238
import R.M47130
import R.M88987
import R.M07460
import R.M47355
import R.M19847
import R.M99152
import R.M25883
import R.M94005
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

theorem w381562 (k : Type u) [Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType p]
    [AlgebraicGeometry.LocallyOfFiniteType p']
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : w636910 k p A μ H) :
    w636910 k p' A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem w409221 {X Y : Scheme.{u}} {f : X ⟶ Y}
    (h : AlgebraicGeometry.Smooth f) : AlgebraicGeometry.LocallyOfFiniteType f := by
  have := h
  infer_instance

private theorem w804142 (k : Type u) [w238239 : Field k] {P : Scheme.{u}}
    {p p' : P ⟶ Spec (CommRingCat.of k)}
    (w674330 : AlgebraicGeometry.LocallyOfFiniteType p)
    (w399631 : AlgebraicGeometry.LocallyOfFiniteType p')
    {A A' H H' : P.IdealSheafData} {μ : ℕ}
    (hp : p = p') (hA : A = A') (hH : H = H')
    (h : @w636910 k w238239 P p w674330 A μ H) :
    @w636910 k w238239 P p' w399631 A' μ H' := by
  subst hp
  subst hA
  subst hH
  exact h

private theorem w048202 (k : Type u) [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth q]
    [AlgebraicGeometry.LocallyOfFiniteType q] (e : X ≅ Y)
    [AlgebraicGeometry.LocallyOfFiniteType (e.hom ≫ q)]
    (A : Y.IdealSheafData) (m : ℕ) (H : Y.IdealSheafData)
    (h : w636910 k q A m H) :
    w636910 k (e.hom ≫ q) (A.comap e.hom) m (H.comap e.hom) := by
  have : AlgebraicGeometry.Smooth e.hom := inferInstance
  have hmax : w054139 k (e.hom ≫ q) (A.comap e.hom) m
      = (w054139 k q A m).comap e.hom := by
    rw [w716219, w716219]
    exact w042610 k q e.hom (m - 1) A
  rw [w712406] at h
  rw [w712406]
  intro x
  obtain ⟨U, hU, hxU, w869464⟩ := h (e.hom.base x)
  refine ⟨(TopologicalSpace.Opens.map e.hom.base).obj U, hU.preimage_of_isIso e.hom, hxU, ?_⟩
  rcases w869464 with ⟨hdisj, htop⟩ | ⟨n, c, j, w107961, w171211⟩
  · left
    constructor
    · have hd : Disjoint (⇑e.hom.base ⁻¹' w185976 A m) (⇑e.hom.base ⁻¹' (U : Set ↥Y)) :=
        hdisj.preimage _
      rw [w067517]
      exact hd
    · rw [w581809, htop]
      simp
  · right
    refine ⟨n, w624375.v412612 q e c, j, ?_, ?_⟩
    · rw [w581809, w107961, w624375.w501692]
    · rw [w776106] at w171211
      rw [w776106, w624375.w501692, hmax, w581809]
      exact Scheme.IdealSheafData.comap_mono _ w171211

theorem w449485 (w254445 : w309387.{u})
    (S : w933046.{u}) (w573381 : S.v225906)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @w636910 S.base _ S.scheme S.w011900 w573381.w921582
      S.ideal S.mult H)
    (u : w519411 S.w011900 S.ideal S.mult S.boundary)
    (t : ℕ) (ht : t ≤ u.length)
    [AlgebraicGeometry.LocallyOfFiniteType (u.proj t ≫ S.w011900)] :
    w636910 S.base (u.proj t ≫ S.w011900) (u.ideal t) S.mult
      (w302673.w664967 u H t) := by
  have w974165 : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.w011900) := by
    intro i hi
    have w387345 : AlgebraicGeometry.Smooth (u.w134221.w468724 i) :=
      w570236.w440928 w653086 w573381 u.w134221 i
        (by rw [w519411.w610928]; exact hi)
    rw [w519411.w093766] at w387345
    exact w409221 w387345
  have key : ∀ i : ℕ, i ≤ u.length →
      ∀ inst : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.w011900),
        @w636910 S.base _ _ (u.proj i ≫ S.w011900) inst
          (u.ideal i) S.mult (w302673.w664967 u H i) := by
    intro i
    induction i with
    | zero =>
        intro _ inst
        have hiso : AlgebraicGeometry.LocallyOfFiniteType (u.isoZero.hom ≫ S.w011900) := by
          rw [← u.proj_zero]
          exact inst
        refine w804142 S.base hiso inst ?_ (u.w263128).symm
          (w302673.w893968 u H).symm
          (@w048202 S.base _ _ _ S.w011900 w573381.smooth
            w573381.w921582 u.isoZero hiso S.ideal S.mult H hH)
        rw [u.proj_zero]
    | succ j ih =>
        intro hj inst
        have hjl : j < u.length := hj
        have w159025 : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.w011900) :=
          w974165 j (le_of_lt hjl)
        have w388350 : AlgebraicGeometry.LocallyOfFiniteType (u.w134221.w468724 j) := by
          rw [w519411.w093766]
          exact w159025
        have w886524 : AlgebraicGeometry.LocallyOfFiniteType
            (u.w134221.w468724 (j + 1)) := by
          rw [w519411.w093766]
          exact inst
        have hlt : j < u.w134221.tow129261.length := by
          rw [w519411.w610928]
          exact hjl
        have hadm := w804142 S.base w159025 w388350
          (w519411.w093766 u j).symm
          (w519411.w510445 u j).symm
          (rfl : w302673.w664967 u H j = w302673.w664967 u H j)
          (ih (le_of_lt hjl) w159025)
        have w424931 := @w309387.w688682 w254445 S w573381 w472461 u.w134221
          j hlt w388350 w886524 (w302673.w664967 u H j) hadm
        have w918774 : w138317 (u.w134221.w058096 j) (u.w134221.center j)
            (w302673.w664967 u H j) = w302673.w664967 u H (j + 1) := by
          simp only [w519411.w717568, w519411.w502449,
            w302673.w481804]
          rfl
        exact w804142 S.base w886524 inst
          (w519411.w093766 u (j + 1))
          (w519411.w510445 u (j + 1)) w918774 w424931
  exact key t ht (w974165 t ht)

private theorem w909176 {X : Scheme.{u}} (I : X.IdealSheafData)
    (w418967 : AlgebraicGeometry.IsReduced I.subscheme) : I.radical ≤ I := by
  have := w418967
  have w441061 : Scheme.Hom.ker I.subschemeι = I := Scheme.IdealSheafData.ker_subschemeι I
  have hmem : I ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) :=
    le_of_eq w441061.symm
  have hle := Scheme.IdealSheafData.le_ofIdeals_iff.mp hmem
  have hgoal : I.radical ≤ Scheme.IdealSheafData.ofIdeals
      (fun U : X.affineOpens =>
        RingHom.ker (CommRingCat.Hom.hom (Scheme.Hom.app I.subschemeι U.1))) := by
    refine Scheme.IdealSheafData.le_ofIdeals_iff.mpr ?_
    intro U
    rw [Scheme.IdealSheafData.radical_ideal]
    intro x hx
    obtain ⟨n, hn⟩ := hx
    have hR := AlgebraicGeometry.IsReduced.component_reduced
      (X := I.subscheme) (I.subschemeι ⁻¹ᵁ U.1)
    refine RingHom.mem_ker.mpr (hR.eq_zero _ ⟨n, ?_⟩)
    rw [← map_pow]
    exact RingHom.mem_ker.mp (hle U hn)
  exact le_trans hgoal (le_of_eq w441061)

theorem w347917 (w254445 : w309387.{u})
    (S : w933046.{u}) (w573381 : S.v225906)
    (w472461 : ∀ x : ↥S.scheme, w900427 S.ideal x ≤ (S.mult : ℕ∞))
    (H : S.scheme.IdealSheafData)
    (hH : @w636910 S.base _ S.scheme S.w011900 w573381.w921582
      S.ideal S.mult H)
    (u : w519411 S.w011900 S.ideal S.mult S.boundary)
    (h0 : w059955 (u.proj 0 ≫ S.w011900) [w302673.w664967 u H 0])
    (t : ℕ) (ht : t ≤ u.length) :
    w059955 (u.proj t ≫ S.w011900)
      (w302673.w664967 u H t :: (u.boundary t).drop S.boundary.length) := by
  have hsmooth : ∀ i : ℕ, i ≤ u.length →
      AlgebraicGeometry.Smooth (u.proj i ≫ S.w011900) := by
    intro i hi
    have w387345 : AlgebraicGeometry.Smooth (u.w134221.w468724 i) :=
      w570236.w440928 w653086 w573381 u.w134221 i
        (by rw [w519411.w610928]; exact hi)
    rw [w519411.w093766] at w387345
    exact w387345
  have w036682 : ∀ i : ℕ, i < u.length →
      w302673.w664967 u H i ≤ u.center i := by
    intro i hi
    have w944225 : AlgebraicGeometry.Smooth (u.proj i ≫ S.w011900) := hsmooth i (le_of_lt hi)
    have w404611 : AlgebraicGeometry.LocallyOfFiniteType (u.proj i ≫ S.w011900) :=
      w409221 w944225
    have hcz : CharZero S.base := w573381.charZero
    have hadm := w449485 w254445 S w573381 w472461 H hH u i (le_of_lt hi)
    have hcos := hadm.w151882 w573381.one_le_mult
    have hsupp : (((u.center i).support : Set ↥(u.obj i))) ⊆
        (((w302673.w664967 u H i).support : Set ↥(u.obj i))) :=
      Set.Subset.trans (u.w425098 i hi) hcos
    have w972619 : (u.center i).support ≤ (w302673.w664967 u H i).support :=
      SetLike.coe_subset_coe.mp hsupp
    have h1 : w302673.w664967 u H i ≤
        Scheme.IdealSheafData.vanishingIdeal (u.center i).support :=
      (Scheme.IdealSheafData.gc _ _).mp w972619
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h1
    have w674063 : AlgebraicGeometry.Smooth
        ((u.center i).subschemeι ≫ (u.proj i ≫ S.w011900)) := u.w402044 i hi
    have w418967 : AlgebraicGeometry.IsReduced (u.center i).subscheme :=
      w235615 ((u.center i).subschemeι ≫ (u.proj i ≫ S.w011900))
    exact le_trans h1 (w909176 (u.center i) w418967)
  revert ht
  induction t with
  | zero =>
      intro _
      have hb : (u.boundary 0).drop S.boundary.length = [] := by
        rw [u.boundary_zero]
        simp
      rw [hb]
      exact h0
  | succ j ih =>
      intro hj
      have hjl : j < u.length := hj
      have w061180 : j ≤ u.length := le_of_lt hjl
      have w929243 : AlgebraicGeometry.Smooth (u.proj j ≫ S.w011900) := hsmooth j w061180
      have hlj : AlgebraicGeometry.LocallyOfFiniteType (u.proj j ≫ S.w011900) :=
        w409221 w929243
      have w298583 : AlgebraicGeometry.IsNoetherian (u.obj (j + 1)) :=
        w570236.w052950 w653086 w573381 u.w134221 (j + 1)
          (by rw [w519411.w610928]; exact hj)
      have hnsp : TopologicalSpace.NoetherianSpace ↥(u.obj (j + 1)) := inferInstance
      have w396488 : w059955 (u.proj j ≫ S.w011900)
          (w302673.w664967 u H j :: (u.boundary j).drop S.boundary.length) := ih w061180
      have w799734 : w537593 (u.proj j ≫ S.w011900) (u.center j)
          ((u.boundary j).drop S.boundary.length) := by
        have w491845 := u.w164846 j hjl
        rw [← List.take_append_drop S.boundary.length (u.boundary j)] at w491845
        exact w537593.w657660 w491845
      have hcons : w537593 (u.proj j ≫ S.w011900) (u.center j)
          (w302673.w664967 u H j :: (u.boundary j).drop S.boundary.length) := by
        have w480449 : AlgebraicGeometry.Smooth (u.w134221.w468724 j) := by
          rw [w519411.w093766]
          exact w929243
        have hlt : j < u.w134221.tow129261.length := by
          rw [w519411.w610928]
          exact hjl
        have w014034 : w059955 (u.w134221.w468724 j)
            (w302673.w664967 u H j :: (u.boundary j).drop S.boundary.length) := by
          rw [w519411.w093766]
          exact w396488
        have w343866 : w537593 (u.w134221.w468724 j) (u.w134221.center j)
            ((u.boundary j).drop S.boundary.length) := by
          rw [w519411.w093766, w519411.w502449]
          exact w799734
        have w271621 : w302673.w664967 u H j ≤ u.w134221.center j := by
          rw [w519411.w502449]
          exact w036682 j hjl
        have hres := @w309387.w605693 w254445 S u.w134221 j hlt w480449
          (w302673.w664967 u H j) ((u.boundary j).drop S.boundary.length)
          w014034 w343866 w271621
        rw [w519411.w093766, w519411.w502449] at hres
        exact hres
      have w700477 : (u.boundary (j + 1)).drop S.boundary.length =
          ((u.boundary j).drop S.boundary.length).map
              (w138317 (u.map j) (u.center j)) ++
            [w642662 (u.map j) (u.center j)] :=
        u.w106787 hjl S.boundary.length
          (by rw [u.v187345 j w061180]; omega)
      rw [w700477, w302673.w481804, u.w375097 j, Category.assoc]
      exact w523390 (u.proj j ≫ S.w011900) (u.map j)
        (u.center j) (w302673.w664967 u H j)
        ((u.boundary j).drop S.boundary.length) (u.w422292 j hjl) w396488 hcons

end w947660

end
