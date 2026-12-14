import Mathlib
import R.M94334
import R.M25534
import R.M98547
import R.M66304
import R.M97060
import R.M89764
import R.M21731
import R.M17658
import R.M65300
import R.M04974
import R.M12810
import R.M60657
import R.M91866
import R.M92401
import R.M27196
import R.M11020
import R.M08114
import R.M54429
import R.M10459
import R.M91027
import R.M44920
import R.M49707
import R.M87560
import R.M17238
import R.M25903
import R.M01475
import R.M07460
import R.M19847
import R.M45126
import R.M99152
import R.M45287
import R.M75610
import R.M91582
import R.M69250
import R.M37177
import R.M20159
import R.M31313
import R.M80076
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w315883

def w315840 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (D : w716446 k Y w864074) (A : w940945.{u}) (t : ℕ) :
    (w625821 k Y w864074 D A).v482225 t ⟶ Spec (CommRingCat.of k) :=
  (w625821 k Y w864074 D A).w455660 t

theorem w980548 (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (D : w716446 k Y w864074) (A : w940945.{u}) (t : ℕ) :
    w315840 k Y w864074 D A t = (w625821 k Y w864074 D A).w455660 t :=
  rfl

theorem w362167 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w534533 k Y w864074) (t : ℕ)
    {C : Set ↥(S.w917469 t)} (hC : C ∈ S.w480388 t) :
    C ⊆ S.w584232 t := by
  rw [w534533.w938959]
  exact Set.subset_sUnion_of_mem hC

theorem w479268 {X X' W : Scheme.{u}} (f : X ⟶ W) (g : X' ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    (h : AlgebraicGeometry.Scheme.Hom.ker f = AlgebraicGeometry.Scheme.Hom.ker g) :
    ∃ e : X ≅ X', e.hom ≫ g = f := by
  have hgf : AlgebraicGeometry.Scheme.Hom.ker f ≤ AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq h
  have hfg : AlgebraicGeometry.Scheme.Hom.ker g ≤ AlgebraicGeometry.Scheme.Hom.ker f :=
    le_of_eq h.symm
  obtain ⟨ψ, w994228⟩ : ∃ ψ : X ⟶ X', ψ ≫ g = f :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift g f hfg,
      AlgebraicGeometry.IsClosedImmersion.lift_fac g f hfg⟩
  obtain ⟨φ, w285404⟩ : ∃ φ : X' ⟶ X, φ ≫ f = g :=
    ⟨AlgebraicGeometry.IsClosedImmersion.lift f g hgf,
      AlgebraicGeometry.IsClosedImmersion.lift_fac f g hgf⟩
  have : CategoryTheory.Mono f := inferInstance
  have : CategoryTheory.Mono g := inferInstance
  have h1 : ψ ≫ φ = 𝟙 X := by
    apply (CategoryTheory.cancel_mono f).1
    rw [Category.assoc, w285404, w994228, Category.id_comp]
  have h2 : φ ≫ ψ = 𝟙 X' := by
    apply (CategoryTheory.cancel_mono g).1
    rw [Category.assoc, w994228, w285404, Category.id_comp]
  exact ⟨⟨ψ, φ, h1, h2⟩, w994228⟩

theorem w467390 {X₁ Y₁ U V : Scheme.{u}}
    (f : X₁ ⟶ Y₁) [AlgebraicGeometry.QuasiCompact f] (g : V ⟶ Y₁)
    [AlgebraicGeometry.IsOpenImmersion g] (f' : U ⟶ V) (g' : U ⟶ X₁)
    (H : CategoryTheory.IsPullback g' f' f g) :
    AlgebraicGeometry.Scheme.Hom.ker f' =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap g := by
  have : AlgebraicGeometry.QuasiCompact f' := w947660.w836150 H
  exact w947660.w900051 H

private theorem w721291 {X X' Sc : Scheme.{u}} (e : X ≅ X') (g : X' ⟶ Sc)
    (h : AlgebraicGeometry.Smooth (e.hom ≫ g)) : AlgebraicGeometry.Smooth g := by
  have := h
  have hg : AlgebraicGeometry.Smooth (e.inv ≫ (e.hom ≫ g)) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at hg

theorem w892393 {A B V W Sc : Scheme.{u}} (e : A ≅ B)
    (ι₀ : A ⟶ V) (a : V ⟶ W) (g : B ⟶ W) (q : W ⟶ Sc)
    (he : e.hom ≫ g = ι₀ ≫ a)
    (h : AlgebraicGeometry.Smooth (ι₀ ≫ a ≫ q)) :
    AlgebraicGeometry.Smooth (g ≫ q) := by
  refine w721291 e (g ≫ q) ?_
  have key : e.hom ≫ g ≫ q = ι₀ ≫ a ≫ q := by
    rw [← Category.assoc, he, Category.assoc]
  rw [key]
  exact h

theorem w477651 {W Z : Scheme.{u}} [AlgebraicGeometry.IsReduced W]
    (f : W ⟶ Z) :
    (AlgebraicGeometry.Scheme.Hom.ker f).radical = AlgebraicGeometry.Scheme.Hom.ker f := by
  have hle : (AlgebraicGeometry.Scheme.Hom.ker f).radical
      ≤ AlgebraicGeometry.Scheme.Hom.ker f := by
    show (AlgebraicGeometry.Scheme.Hom.ker f).radical ≤
      AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals
        (fun U : Z.affineOpens =>
          RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)))
    rw [AlgebraicGeometry.Scheme.IdealSheafData.le_ofIdeals_iff]
    intro U
    have h1 : (AlgebraicGeometry.Scheme.Hom.ker f).ideal U ≤
        RingHom.ker (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.app f U.1)) :=
      AlgebraicGeometry.Scheme.IdealSheafData.ideal_ofIdeals_le _ U
    refine le_trans (Ideal.radical_mono h1) ?_
    exact Ideal.isRadical_bot.comap _
  exact le_antisymm hle (AlgebraicGeometry.Scheme.IdealSheafData.le_radical _)

theorem w156816 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {E : List X.IdealSheafData}
    (s : w947660.w165114 p I E) (hI : w947660.w378854 I) :
    ∀ i : ℕ, i ≤ s.tow129261.length → w947660.w378854 (s.ideal i) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h0 : s.ideal 0 = I.comap s.tow129261.isoZero.hom := by
      rw [s.w263128, w947660.w129261.w019596]
    rw [h0]
    exact w947660.w393985 s.tow129261.isoZero I hI
  | succ i ih =>
    intro hi
    have hi' : i < s.tow129261.length := hi
    have w592256 : (s.tow129261.center i).comap (s.tow129261.w058096 i) ^ 1 * s.ideal (i + 1)
        = (s.ideal i).comap (s.tow129261.w058096 i) := by
      have h2 := s.w723795 i hi'
      rw [w947660.w319826] at h2
      rw [pow_one]
      exact h2
    exact w947660.w887952 w947660.w653086
      (s.tow129261.w058096 i) (s.tow129261.center i)
      (s.tow129261.w836267 i hi') 1 (s.ideal i) (s.ideal (i + 1)) w592256
      (ih (Nat.le_of_succ_le hi))

theorem w285034 {k : Type u} [Field k] [CharZero k] {W : Scheme.{u}}
    (p : W ⟶ Spec (CommRingCat.of k)) (hp : AlgebraicGeometry.Smooth p)
    (I Z : W.IdealSheafData) (Mem : Set ↥W)
    (w632393 : w947660.w515323 W p I 1 Mem Z)
    (T : Set ↥W) (w344921 : IsClosed T) (w081320 : IsIrreducible T)
    (ξ x : ↥W) (hξ : IsGenericPoint ξ T) (hx : x ∈ T)
    (w805141 : AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
        (⟨T, w344921⟩ : TopologicalSpace.Closeds ↥W)).subschemeι ≫ p))
    (hcomp : ∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ T)
    (hxi : ξ ∉ (Z.support : Set ↥W))
    (hdisj : Disjoint T Mem)
    (w763468 : ∀ z ∈ T, w529250 I
      (Scheme.IdealSheafData.vanishingIdeal (⟨T, w344921⟩ : TopologicalSpace.Closeds ↥W)) z)
    (w167635 : x ∈ (Z.support : Set ↥W)) : False := by
  have w668883 := w293915
    (w632393.w548770 (⊤ : W.Opens).ι)
  refine w103657 w266432 w954235 p I Z 1 Mem
    ⟨T, ξ, x, w344921, w081320, hξ, hx⟩ ⊤ ?_ w668883 hp rfl ?_ hcomp hxi hdisj ?_ w167635
  · simp
  · rw [w198017]
    exact w805141
  · intro z hz
    rw [w198017]
    exact w763468 z hz

private theorem w824603 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (S : w534533 k Y w864074) (w387345 : AlgebraicGeometry.Smooth w864074) :
    AlgebraicGeometry.Smooth (S.w440371 0 ≫ S.w065347 0) := by
  have : AlgebraicGeometry.Smooth w864074 := w387345
  have w441061 : AlgebraicGeometry.Scheme.Hom.ker (S.w440371 0)
      = AlgebraicGeometry.Scheme.Hom.ker (S.emb ≫ S.w481659.isoZero.inv) := by
    rw [w534533.w856273, Scheme.IdealSheafData.ker_subschemeι,
      w534533.w714133]
  obtain ⟨e, he⟩ :=
    w479268 (S.w440371 0) (S.emb ≫ S.w481659.isoZero.inv) w441061
  have w173505 : S.w481659.isoZero.inv ≫ S.w065347 0 = S.w398194 := by
    rw [w534533.w154857, w947660.w129261.w019596,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have key : e.hom ≫ w864074 = S.w440371 0 ≫ S.w065347 0 := by
    rw [← he]
    simp only [Category.assoc]
    rw [w173505, S.w095243]
  rw [← key]
  infer_instance

private theorem w849453 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (S : w534533 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (i : ℕ) (hi' : i < S.v725453)
    (ih' : AlgebraicGeometry.Smooth (S.w440371 i ≫ S.w065347 i))
    (w005232 : ∀ y : ↥(S.w917469 (i + 1)),
      (S.w034668 i).base ((S.w440371 (i + 1)).base y) ∉
        ((S.w558126 i).support : Set ↥(S.v538031 i))) :
    AlgebraicGeometry.Smooth (S.w440371 (i + 1) ≫ S.w065347 (i + 1)) := by
  have := ih'
  have w402107 : AlgebraicGeometry.IsReduced (S.w917469 i) :=
    w534533.w602566 S hN i (Nat.le_of_lt hi')
  have w444926 : AlgebraicGeometry.IsReduced (S.w917469 (i + 1)) :=
    w534533.w602566 S hN (i + 1) hi'
  set U : (S.v538031 (i + 1)).Opens :=
    (TopologicalSpace.Opens.map (S.w034668 i).base).obj (S.w469396 i) with w061485
  have w455757 : (U : Set ↥(S.v538031 (i + 1))) ⊆
      ⇑(S.w034668 i).base ⁻¹'
        ((S.w469396 i : (S.v538031 i).Opens) : Set ↥(S.v538031 i)) := fun _ hx => hx
  have hgi : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ S.w034668 i) :=
    w534533.w050457 S i hi' U w455757
  have w172281 : Set.range ⇑(S.w440371 (i + 1)).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro z ⟨y, rfl⟩
    exact (S.w806908 i _).mpr (w005232 y)
  set j := AlgebraicGeometry.IsOpenImmersion.lift U.ι (S.w440371 (i + 1)) w172281 with w813525
  have hj : j ≫ U.ι = S.w440371 (i + 1) :=
    AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hjc : AlgebraicGeometry.IsClosedImmersion (j ≫ U.ι) := by
    rw [hj]; infer_instance
  have : AlgebraicGeometry.IsClosedImmersion j :=
    AlgebraicGeometry.IsClosedImmersion.of_comp j U.ι
  have hbase : ∀ y : ↥(S.w917469 (i + 1)),
      U.ι.base (j.base y) = (S.w440371 (i + 1)).base y := by
    intro y
    rw [show U.ι.base (j.base y) = (j ≫ U.ι).base y from rfl, hj]
  have w323772 : ∀ y : ↥(S.w917469 (i + 1)),
      (S.w034668 i).base ((S.w440371 (i + 1)).base y)
        = (S.w440371 i).base ((S.w630109 i).base y) := by
    intro y
    have h : (S.w630109 i ≫ S.w440371 i).base y
        = (S.w440371 (i + 1) ≫ S.w034668 i).base y := by
      rw [S.w744473 i]
    exact h.symm
  set pre : Set ↥(U.toScheme) := ⇑(U.ι ≫ S.w034668 i).base ⁻¹'
      (((S.w673570 i).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
        Set ↥(S.v538031 i)) with hpre
  have w025714 : IsClosed pre := by
    rw [hpre]
    exact (S.w673570 i).support.2.preimage
      (U.ι ≫ S.w034668 i).base.hom.continuous
  have w635883 : S.w673570 i = AlgebraicGeometry.Scheme.Hom.ker (S.w440371 i) := by
    rw [w534533.w856273, Scheme.IdealSheafData.ker_subschemeι]
  have h1 : Scheme.IdealSheafData.vanishingIdeal
      ((S.w673570 i).support) = S.w673570 i := by
    rw [Scheme.IdealSheafData.vanishingIdeal_support, w635883]
    exact w477651 (S.w440371 i)
  have w138542 : (S.w673570 i).comap (U.ι ≫ S.w034668 i)
      = Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) := by
    calc (S.w673570 i).comap (U.ι ≫ S.w034668 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            ((S.w673570 i).support)).comap (U.ι ≫ S.w034668 i) := by rw [h1]
      _ = Scheme.IdealSheafData.vanishingIdeal
            (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme)) :=
          w498932 (U.ι ≫ S.w034668 i) _ _ rfl
  have w372377 : Set.range ⇑j.base = pre := by
    rw [hpre]
    ext z
    simp only [Set.mem_range, Set.mem_preimage]
    constructor
    · rintro ⟨y, rfl⟩
      rw [show (U.ι ≫ S.w034668 i).base (j.base y)
          = (S.w034668 i).base (U.ι.base (j.base y)) from rfl, hbase y, w323772 y,
        ← Scheme.IdealSheafData.range_subschemeι (S.w673570 i)]
      exact ⟨(S.w630109 i).base y, rfl⟩
    · intro hz
      have w453528 : U.ι.base z ∈ ((U : (S.v538031 (i + 1)).Opens) :
          Set ↥(S.v538031 (i + 1))) := by
        rw [← Scheme.Opens.range_ι U]
        exact ⟨z, rfl⟩
      have hnc : (S.w034668 i).base (U.ι.base z) ∉
          (((S.w558126 i).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
            Set ↥(S.v538031 i)) :=
        (S.w806908 i _).mp (w455757 w453528)
      have w660186 : (S.w034668 i).base (U.ι.base z) ∈
          (((S.w673570 i).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
            Set ↥(S.v538031 i)) := hz
      have w227885 : Set.range ⇑(S.w440371 (i + 1)).base
          = closure (⇑(S.w034668 i).base ⁻¹'
              ((((S.w673570 i).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
                  Set ↥(S.v538031 i)) \
                (((S.w558126 i).support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
                  Set ↥(S.v538031 i)))) :=
        w534533.w664254 S hN i hi'
      have hx : U.ι.base z ∈ Set.range ⇑(S.w440371 (i + 1)).base := by
        rw [w227885]
        exact subset_closure ⟨w660186, hnc⟩
      obtain ⟨w, hw⟩ := hx
      refine ⟨w, ?_⟩
      apply U.ι.isOpenEmbedding.injective
      rw [hbase w, hw]
  have w463468 : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι.base
        = pre := by
    rw [w947660.w953365,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.w087276 _ _
  obtain ⟨e, he⟩ := w947660.w775365 j
    (Scheme.IdealSheafData.vanishingIdeal
      (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
    (w372377.trans w463468.symm)
  have w832227 : AlgebraicGeometry.Smooth
      ((S.w673570 i).subschemeι ≫ S.w065347 i) := by
    rw [← w534533.w856273]
    exact ih'
  have w710136 := w619013
    (U.ι ≫ S.w034668 i) (S.w673570 i) (S.w065347 i) w832227
  rw [w138542] at w710136
  have w378092 : S.w034668 i ≫ S.w065347 i = S.w065347 (i + 1) := by
    rw [w534533.w154857, w534533.w154857, ← Category.assoc,
      ← w947660.w129261.w877406]
  have hgoal : S.w440371 (i + 1) ≫ S.w065347 (i + 1)
      = e.hom ≫ ((Scheme.IdealSheafData.vanishingIdeal
          (⟨pre, w025714⟩ : TopologicalSpace.Closeds ↥(U.toScheme))).subschemeι
          ≫ ((U.ι ≫ S.w034668 i) ≫ S.w065347 i)) := by
    rw [← hj, ← w378092, ← he]
    simp only [Category.assoc]
  rw [hgoal]
  have := w710136
  infer_instance

private theorem w506872
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u})
    (w474469 : ∀ C₁ C₂ : Set ↥((D.w386473 A).w917469 0),
      C₁ ∈ irreducibleComponents ↥((D.w386473 A).w917469 0) →
      C₂ ∈ irreducibleComponents ↥((D.w386473 A).w917469 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ),
      (∀ s, s ≤ t → ∀ y : ↥((D.w386473 A).w917469 s),
        (D.w386473 A).v462320 s (((D.w386473 A).w440371 s).base y)) →
      t ≤ (D.w386473 A).v725453 →
      ∀ C : Set ↥((D.w386473 A).w917469 t),
        C ∈ irreducibleComponents ↥((D.w386473 A).w917469 t) →
        ∀ w746262 : IsClosed (⇑((D.w386473 A).w440371 t).base '' C),
        ∀ x : ↥((D.w386473 A).v538031 t),
          x ∈ ⇑((D.w386473 A).w440371 t).base '' C →
          w529250 ((w625821 k Y w864074 D A).ideal t)
            (Scheme.IdealSheafData.vanishingIdeal
              (⟨⇑((D.w386473 A).w440371 t).base '' C, w746262⟩ :
                TopologicalSpace.Closeds ↥((D.w386473 A).v538031 t))) x := by
  intro t
  induction t with
  | zero =>
    intro _ _ C hC w746262 x hx
    classical
    have w832062 : TopologicalSpace.NoetherianSpace ↥((D.w386473 A).w917469 0) :=
      (D.w386473 A).w416817 (w737462 D A) 0
        (Nat.zero_le _)
    have w246726 := (D.w386473 A).w654728 0
    have w843856 : IsClosed (Set.range ⇑((D.w386473 A).w440371 0).base) := w246726.isClosed_range
    have w469856 := w722117 D A w843856
    obtain ⟨w839332, w420561⟩ : ∃ B : Set ↥((D.w386473 A).v538031 0),
        B = ⋃ C'' ∈ (irreducibleComponents ↥((D.w386473 A).w917469 0) \ {C}),
          ⇑((D.w386473 A).w440371 0).base '' C'' := ⟨_, rfl⟩
    have hfin : (irreducibleComponents ↥((D.w386473 A).w917469 0) \ {C}).Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset Set.sdiff_subset
    have w914715 : IsClosed w839332 := by
      rw [w420561]
      exact hfin.isClosed_biUnion fun C'' hC'' =>
        w246726.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC''.1)
    have hxU : x ∈ w839332ᶜ := by
      intro hmem
      rw [w420561] at hmem
      obtain ⟨C'', w171334, hxim⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨z, w693874, hz⟩ := hxim
      obtain ⟨w, w932404, hw⟩ := hx
      have hzw : z = w := w246726.injective (hz.trans hw.symm)
      rw [hzw] at w693874
      have w713276 : C'' ≠ C := fun h => w171334.2 (Set.mem_singleton_iff.mpr h)
      exact Set.disjoint_left.mp (w474469 C'' C w171334.1 hC w713276) w693874 w932404
    have w133056 : (Set.range ⇑((D.w386473 A).w440371 0).base) ∩ w839332ᶜ
        = (⇑((D.w386473 A).w440371 0).base '' C) ∩ w839332ᶜ := by
      ext z
      constructor
      · rintro ⟨⟨w, rfl⟩, hz⟩
        refine ⟨?_, hz⟩
        by_cases hw : w ∈ C
        · exact ⟨w, hw, rfl⟩
        · refine absurd ?_ hz
          rw [w420561]
          refine Set.mem_biUnion ⟨irreducibleComponent_mem_irreducibleComponents w, ?_⟩
            ⟨w, mem_irreducibleComponent, rfl⟩
          intro h
          exact hw (h ▸ mem_irreducibleComponent)
      · rintro ⟨⟨w, w932404, rfl⟩, hz⟩
        exact ⟨⟨w, rfl⟩, hz⟩
    rw [w469856]
    exact w593099 _ _ ⟨w839332ᶜ, w914715.isOpen_compl⟩ _ hxU w133056
  | succ i ih =>
    intro w005232 hi C hC w746262 x hx
    classical
    have hN := w737462 D A
    have hi' : i < (D.w386473 A).v725453 := Nat.lt_of_succ_le hi
    have hilt : i < (w625821 k Y w864074 D A).length := hi'
    obtain ⟨η, w647853⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
    obtain ⟨C', w955584, w018422, _⟩ :=
      (D.w386473 A).w478564 hN i hi' C hC η w647853
    have w834627 : IsClosed (⇑((D.w386473 A).w440371 i).base '' C') :=
      ((D.w386473 A).w654728 i).isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ w955584)
    obtain ⟨y, w567796, hxy⟩ := hx
    have w476129 : (D.w386473 A).v462320 (i + 1) x := by
      rw [← hxy]
      exact w005232 (i + 1) le_rfl y
    have hnot := (((D.w386473 A).w937407 i x).mp w476129).1
    have w289653 : ((D.w386473 A).w034668 i).base x ∈
        ⇑((D.w386473 A).w440371 i).base '' C' :=
      w534533.w132649 (D.w386473 A) i C η w647853
        C' w018422 x ⟨y, w567796, hxy⟩
    obtain ⟨V, hxV, w833412⟩ := (w783211 _ _ _).mp
      (ih (fun s hs => w005232 s (le_trans hs (Nat.le_succ i))) (Nat.le_of_succ_le hi)
        C' w955584 w834627 _ w289653)
    obtain ⟨V', hV'⟩ : ∃ V' : ((D.w386473 A).v538031 i).Opens, V' = V := ⟨V, rfl⟩
    have w074868 : ((D.w386473 A).w034668 i).base x ∈ V' := by
      rw [hV']; exact hxV
    have w550291 : ((w625821 k Y w864074 D A).ideal i).comap V'.ι
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
              TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap V'.ι := by
      rw [hV']; exact w833412
    obtain ⟨U, w119769⟩ : ∃ U : ((D.w386473 A).v538031 (i + 1)).Opens,
        U = (TopologicalSpace.Opens.map ((D.w386473 A).w034668 i).base).obj
          (V' ⊓ (D.w386473 A).w469396 i) := ⟨_, rfl⟩
    have w455757 : (U : Set ↥((D.w386473 A).v538031 (i + 1))) ⊆
        ⇑((D.w386473 A).w034668 i).base ⁻¹'
          (((D.w386473 A).w469396 i : ((D.w386473 A).v538031 i).Opens) :
            Set ↥((D.w386473 A).v538031 i)) := by
      rw [w119769]
      intro z hz
      exact hz.2
    have w775804 : ∀ z : ↥U, ((D.w386473 A).w034668 i).base (U.ι.base z) ∉
        (((D.w386473 A).w558126 i).support :
          Set ↥((D.w386473 A).v538031 i)) := by
      intro z
      exact w455757 z.2
    have hxU : x ∈ U := by
      rw [w119769]
      exact ⟨w074868, ((D.w386473 A).w806908 i _).mpr hnot⟩
    have : AlgebraicGeometry.IsOpenImmersion (U.ι ≫ (D.w386473 A).w034668 i) :=
      w534533.w050457 (D.w386473 A) i hi' U w455757
    have w647923 : ((w625821 k Y w864074 D A).w504989 i).comap U.ι = ⊤ := by
      refine w947660.w754318 _ _ ?_
      rw [Set.disjoint_left]
      intro z hz hmem
      rw [(w625821 k Y w864074 D A).w354559 i] at hmem
      exact absurd (w334762
        ((w625821 k Y w864074 D A).w058096 i) _ z hmem) (w455757 hz)
    have w513829 : ((w625821 k Y w864074 D A).ideal (i + 1)).comap U.ι
        = ((w625821 k Y w864074 D A).ideal i).comap
            (U.ι ≫ (D.w386473 A).w034668 i) :=
      w412356 _ U _ _ _
        ((w625821 k Y w864074 D A).w723795 i hilt) w647923
    have hle : U ≤ (TopologicalSpace.Opens.map
        ((D.w386473 A).w034668 i).base).obj V' := by
      rw [w119769]
      intro z hz
      exact hz.1
    have w376816 : ((w625821 k Y w864074 D A).ideal i).comap
          (U.ι ≫ (D.w386473 A).w034668 i)
        = (Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
              TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap
            (U.ι ≫ (D.w386473 A).w034668 i) :=
      AlgebraicGeometry.Scheme.IdealSheafData.w849769
        ((D.w386473 A).w034668 i) V' U hle _ _ w550291
    have hLHS : (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 A).w440371 i).base '' C', w834627⟩ :
            TopologicalSpace.Closeds ↥((D.w386473 A).v538031 i))).comap
          (U.ι ≫ (D.w386473 A).w034668 i)
        = Scheme.IdealSheafData.vanishingIdeal
            (w947660.w902464 U.ι
              (⟨⇑((D.w386473 A).w440371 (i + 1)).base '' C, w746262⟩ :
                TopologicalSpace.Closeds ↥((D.w386473 A).v538031 (i + 1)))) := by
      refine w947660.w459512
        (U.ι ≫ (D.w386473 A).w034668 i) _ _ ?_
      ext z
      have hcb : (U.ι ≫ (D.w386473 A).w034668 i).base z
          = ((D.w386473 A).w034668 i).base (U.ι.base z) := rfl
      have hiff := w534533.w125198
        (D.w386473 A) hN i hi' C η w647853 C' w018422 (U.ι.base z) (w775804 z)
      constructor
      · intro hz
        have w922698 : U.ι.base z ∈ ⇑((D.w386473 A).w440371 (i + 1)).base '' C := hz
        have hz2 : ((D.w386473 A).w034668 i).base (U.ι.base z)
            ∈ ⇑((D.w386473 A).w440371 i).base '' C' := hiff.mpr w922698
        have hz3 : (U.ι ≫ (D.w386473 A).w034668 i).base z
            ∈ ⇑((D.w386473 A).w440371 i).base '' C' := by
          rw [hcb]; exact hz2
        exact hz3
      · intro hz
        have w922698 : (U.ι ≫ (D.w386473 A).w034668 i).base z
            ∈ ⇑((D.w386473 A).w440371 i).base '' C' := hz
        have hz2 : ((D.w386473 A).w034668 i).base (U.ι.base z)
            ∈ ⇑((D.w386473 A).w440371 i).base '' C' := by
          rw [← hcb]; exact w922698
        exact hiff.mp hz2
    refine (w783211 _ _ _).mpr ⟨U, hxU, ?_⟩
    exact w513829.trans (w376816.trans (hLHS.trans
      (w947660.w498932 U.ι
        (⟨⇑((D.w386473 A).w440371 (i + 1)).base '' C, w746262⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).v538031 (i + 1)))).symm))

private theorem w665470
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u})
    (t : ℕ) (ht : t ≤ (D.w386473 A).v725453)
    (w197267 : AlgebraicGeometry.Smooth
      ((D.w386473 A).w440371 t ≫ w315840 k Y w864074 D A t))
    (C : Set ↥((D.w386473 A).w917469 t))
    (hC : C ∈ irreducibleComponents ↥((D.w386473 A).w917469 t))
    (w746262 : IsClosed (⇑((D.w386473 A).w440371 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 A).w440371 t).base '' C, w746262⟩ :
            TopologicalSpace.Closeds ↥((D.w386473 A).v538031 t))).subschemeι ≫
        w315840 k Y w864074 D A t) := by
  have := w197267
  have w533764 : (D.w386473 A).w065347 t = w315840 k Y w864074 D A t := rfl
  have w012129 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.w386473 A).w440371 t ≫ w315840 k Y w864074 D A t) := by
    have h1 := (D.w386473 A).w084584 t ht
    rw [w947660.w534533.w292209, w533764] at h1
    exact h1
  have hclopen : IsClopen C :=
    w947660.w236706
      ((D.w386473 A).w440371 t ≫ w315840 k Y w864074 D A t) C hC
  have hsub := w947660.w935587
      ((D.w386473 A).w440371 t ≫ w315840 k Y w864074 D A t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).w917469 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.w087276 _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.w386473 A).w440371 t).base '' C, w746262⟩ :
          TopologicalSpace.Closeds ↥((D.w386473 A).v538031 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.w087276 _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.w386473 A).w917469 t))).subschemeι ≫
          (D.w386473 A).w440371 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.w386473 A).w440371 t).base '' C, w746262⟩ :
              TopologicalSpace.Closeds ↥((D.w386473 A).v538031 t))).subschemeι.base := by
    rw [Scheme.Hom.w680935, w947660.w953365,
      w947660.w953365,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := w947660.w775365 _ _ hrange
  exact w892393 e _ _ _ _ he hsub

private theorem w500527
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (t : ℕ) (ht : t < (D.w386473 (w567758 hres w062432)).v725453)
    (w197267 : AlgebraicGeometry.Smooth
      ((D.w386473 (w567758 hres w062432)).w440371 t ≫
        w315840 k Y w864074 D (w567758 hres w062432) t))
    (w005232 : ∀ s, s ≤ t →
      ∀ y : ↥((D.w386473 (w567758 hres w062432)).w917469 s),
      (D.w386473 (w567758 hres w062432)).v462320 s
        (((D.w386473 (w567758 hres w062432)).w440371 s).base y))
    (w474469 : ∀ C₁ C₂ :
        Set ↥((D.w386473 (w567758 hres w062432)).w917469 0),
      C₁ ∈ irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂)
    (C : Set ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (hfr : C ∉ (D.w386473 (w567758 hres w062432)).w480388 t)
    (z : ↥((D.w386473 (w567758 hres w062432)).w917469 t)) (hz : z ∈ C) :
    ((D.w386473 (w567758 hres w062432)).w440371 t).base z ∉
      (((D.w386473 (w567758 hres w062432)).w558126 t).support :
        Set ↥((D.w386473 (w567758 hres w062432)).v538031 t)) := by
  classical
  intro hmem
  have w246726 := (D.w386473 (w567758 hres w062432)).w654728 t
  have w746262 : IsClosed
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) :=
    w246726.isClosedMap _ (isClosed_of_mem_irreducibleComponents _ hC)
  obtain ⟨η, hη⟩ := QuasiSober.sober hC.1 (isClosed_of_mem_irreducibleComponents _ hC)
  have w763468 := w506872 D (w567758 hres w062432) w474469 t w005232
    (le_of_lt ht) C hC w746262
  have w953762 := w665470 D
    (w567758 hres w062432) t (le_of_lt ht) w197267 C hC w746262
  have w582799 : AlgebraicGeometry.Smooth
      (w315840 k Y w864074 D (w567758 hres w062432) t) := by
    rw [w980548]
    exact w165114.w648523
      (w625821 k Y w864074 D (w567758 hres w062432)) t (le_of_lt ht)
  have hspec := (w696434.w254489 (w605563 hres) hB
      (w217395 D.w210473)).cert
      (w899520 k D.w210473 D.w398194 (AlgebraicGeometry.Scheme.Hom.ker D.emb) [])
      (w490135 k D.w210473 D.w398194
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) D.w607529 [] D.w113245)
      (le_of_eq (w345824 k D.w210473 D.w398194
        (AlgebraicGeometry.Scheme.Hom.ker D.emb) []))
      t ht
  have w632393 : w947660.w515323
      ((D.w386473 (w567758 hres w062432)).v538031 t)
      (w315840 k Y w864074 D (w567758 hres w062432) t)
      ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t) 1
      (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t,
        (E.support :
          Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)))
      ((D.w386473 (w567758 hres w062432)).w558126 t) := hspec
  have hgen : IsGenericPoint
      (((D.w386473 (w567758 hres w062432)).w440371 t).base η)
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) :=
    w947660.w215152 w246726 hη
  have hirr : IsIrreducible
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) :=
    hC.1.image _ w246726.continuous.continuousOn
  have w611973 :
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) ⊆
      ((((w625821 k Y w864074 D (w567758 hres w062432)).ideal t).support) :
        Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)) := by
    refine w978313 w266432 _ _ _ w746262 ?_
    intro x hx
    rw [w198017]
    exact w763468 x hx
  have hnz : w947660.w378854
      ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t) :=
    w156816 (w625821 k Y w864074 D (w567758 hres w062432))
      D.w607529 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).v538031 t),
      ¬ E ⊆ (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) := by
    intro E hE w985351
    exact (w947660.w027300 _).1 hnz E hE (w985351.trans w611973)
  have hxi : ((D.w386473 (w567758 hres w062432)).w440371 t).base η ∉
      ((((D.w386473 (w567758 hres w062432)).w558126 t).support) :
        Set ↥((D.w386473 (w567758 hres w062432)).v538031 t)) :=
    (D.w386473
      (w567758 hres w062432)).w425429 t
      C hC hfr η hη
  have hdisj : Disjoint
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C)
      (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t,
        (E.support :
          Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨w, w932404, rfl⟩ ha
    obtain ⟨E, hE, w931121⟩ := Set.mem_iUnion₂.mp ha
    exact w401859 D (w567758 hres w062432) t
      (le_of_lt ht) E hE _ w931121 (w005232 t le_rfl w)
  exact w285034
    (w315840 k Y w864074 D (w567758 hres w062432) t) w582799
    ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t)
    ((D.w386473 (w567758 hres w062432)).w558126 t)
    (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t,
      (E.support :
        Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)))
    w632393
    (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) w746262 hirr
    (((D.w386473 (w567758 hres w062432)).w440371 t).base η)
    (((D.w386473 (w567758 hres w062432)).w440371 t).base z)
    hgen ⟨z, hz, rfl⟩ w953762 hcomp hxi hdisj w763468 hmem

theorem w352790
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    (y : ↥((D.w386473 (w567758 hres w062432)).w917469 t)) :
    (D.w386473 (w567758 hres w062432)).v462320 t
      (((D.w386473 (w567758 hres w062432)).w440371 t).base y) := by
  classical
  have := w387345
  have hN := w737462 D (w567758 hres w062432)
  have w332802 : AlgebraicGeometry.Smooth
      ((D.w386473 (w567758 hres w062432)).w440371 0 ≫
        (D.w386473 (w567758 hres w062432)).w065347 0) :=
    w824603 (D.w386473 (w567758 hres w062432)) w387345
  have w474469 : ∀ C₁ C₂ :
        Set ↥((D.w386473 (w567758 hres w062432)).w917469 0),
      C₁ ∈ irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 0) →
      C₂ ∈ irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 0) →
      C₁ ≠ C₂ → Disjoint C₁ C₂ := by
    intro C₁ C₂ h₁ h₂ w713276
    exact w947660.w594767 k _ _ w332802 C₁ h₁ C₂ h₂ w713276
  have main : ∀ s : ℕ, s ≤ (D.w386473 (w567758 hres w062432)).v725453 →
      AlgebraicGeometry.Smooth
        ((D.w386473 (w567758 hres w062432)).w440371 s ≫
          (D.w386473 (w567758 hres w062432)).w065347 s) ∧
      ∀ r, r ≤ s →
        ∀ w : ↥((D.w386473 (w567758 hres w062432)).w917469 r),
        (D.w386473 (w567758 hres w062432)).v462320 r
          (((D.w386473 (w567758 hres w062432)).w440371 r).base w) := by
    intro s
    induction s with
    | zero =>
      intro _
      refine ⟨w332802, ?_⟩
      intro r hr w
      obtain rfl : r = 0 := Nat.le_zero.mp hr
      exact (D.w386473 (w567758 hres w062432)).w279641 _
    | succ i ih =>
      intro hi
      have hi' : i < (D.w386473 (w567758 hres w062432)).v725453 :=
        Nat.lt_of_succ_le hi
      obtain ⟨w260088, w583041⟩ := ih (Nat.le_of_succ_le hi)
      have w802742 : AlgebraicGeometry.Smooth
          ((D.w386473 (w567758 hres w062432)).w440371 i ≫
            w315840 k Y w864074 D (w567758 hres w062432) i) := w260088
      have w798851 : ∀ w :
          ↥((D.w386473 (w567758 hres w062432)).w917469 (i + 1)),
          (D.w386473 (w567758 hres w062432)).v462320 (i + 1)
            (((D.w386473 (w567758 hres w062432)).w440371 (i + 1)).base w) := by
        intro w
        have w524708 : irreducibleComponent w ∈ irreducibleComponents
            ↥((D.w386473 (w567758 hres w062432)).w917469 (i + 1)) :=
          irreducibleComponent_mem_irreducibleComponents w
        obtain ⟨η₁, hη₁⟩ :=
          QuasiSober.sober w524708.1 (isClosed_of_mem_irreducibleComponents _ w524708)
        obtain ⟨C', w955584, w018422, hfr⟩ :=
          (D.w386473 (w567758 hres w062432)).w478564 hN i hi'
            (irreducibleComponent w) w524708 η₁ hη₁
        have hcont : Continuous
            ⇑((D.w386473 (w567758 hres w062432)).w630109 i).base :=
          ((D.w386473 (w567758 hres w062432)).w630109 i).base.hom.continuous
        have w535494 : closure ({η₁} :
            Set ↥((D.w386473
              (w567758 hres w062432)).w917469 (i + 1))) ⊆
            ⇑((D.w386473 (w567758 hres w062432)).w630109 i).base ⁻¹'
              closure ({((D.w386473
                  (w567758 hres w062432)).w630109 i).base η₁} :
                Set ↥((D.w386473
                  (w567758 hres w062432)).w917469 i)) := by
          refine closure_minimal ?_ (isClosed_closure.preimage hcont)
          intro v w573381
          have hv' : v = η₁ := w573381
          subst hv'
          exact subset_closure rfl
        have w932404 : w ∈ closure ({η₁} :
            Set ↥((D.w386473
              (w567758 hres w062432)).w917469 (i + 1))) := by
          rw [hη₁]; exact mem_irreducibleComponent
        have w745158 : ((D.w386473 (w567758 hres w062432)).w630109 i).base w
            ∈ C' := by
          have hmm := w535494 w932404
          rw [Set.mem_preimage, w018422] at hmm
          exact hmm
        have w036682 : ((D.w386473 (w567758 hres w062432)).w440371 i).base
            (((D.w386473 (w567758 hres w062432)).w630109 i).base w)
            = ((D.w386473 (w567758 hres w062432)).w034668 i).base
                (((D.w386473
                  (w567758 hres w062432)).w440371 (i + 1)).base w) := by
          have h : (((D.w386473 (w567758 hres w062432)).w630109 i) ≫
              ((D.w386473 (w567758 hres w062432)).w440371 i)).base w
              = (((D.w386473 (w567758 hres w062432)).w440371 (i + 1)) ≫
                ((D.w386473 (w567758 hres w062432)).w034668 i)).base w := by
            rw [(D.w386473 (w567758 hres w062432)).w744473 i]
          simpa using h
        refine ((D.w386473 (w567758 hres w062432)).w937407 i _).mpr
          ⟨?_, ?_⟩
        · rw [← w036682]
          exact w500527 hres hB w062432 D i hi'
            w802742 w583041 w474469 C' w955584 hfr _ w745158
        · rw [← w036682]
          exact w583041 i le_rfl _
      refine ⟨w849453 (D.w386473 (w567758 hres w062432)) hN i hi'
        w260088 ?_, ?_⟩
      · intro w
        exact (((D.w386473 (w567758 hres w062432)).w937407 i _).mp
          (w798851 w)).1
      · intro r hr w
        rcases Nat.lt_or_ge r (i + 1) with hlt | w112245
        · exact w583041 r (Nat.lt_succ_iff.mp hlt) w
        · obtain rfl : r = i + 1 := le_antisymm hr w112245
          exact w798851 w
  exact (main t ht).2 t le_rfl y

theorem w991699
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    (y : ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (E : ((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t).IdealSheafData)
    (hE : E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t) :
    ((D.w386473 (w567758 hres w062432)).w440371 t).base y ∉
      (E.support :
        Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)) := by
  intro hx
  exact w401859 D (w567758 hres w062432) t ht E hE _ hx
    (w352790 hres hB w062432 D w387345 t ht y)

end w315883

end w947660

end
