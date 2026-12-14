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
import R.M53969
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

private theorem w291430
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) :
    ∀ i, i ≤ (D.w386473 (w567758 hres w062432)).v725453 →
      AlgebraicGeometry.Smooth
        ((D.w386473 (w567758 hres w062432)).w440371 i ≫
          (D.w386473 (w567758 hres w062432)).w065347 i) := by
  have : AlgebraicGeometry.Smooth w864074 := w387345
  have hN := w737462 D (w567758 hres w062432)
  intro i
  induction i with
  | zero =>
      intro _
      set S := D.w386473 (w567758 hres w062432) with w606335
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
  | succ i ih =>
      intro hi
      set S := D.w386473 (w567758 hres w062432) with w606335
      have hi' : i < S.v725453 := hi
      have ih' := ih (Nat.le_of_succ_le hi)
      have w402107 : AlgebraicGeometry.IsReduced (S.w917469 i) :=
        w534533.w602566 S hN i (Nat.le_of_lt hi')
      have w444926 : AlgebraicGeometry.IsReduced (S.w917469 (i + 1)) :=
        w534533.w602566 S hN (i + 1) hi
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
        exact (S.w806908 i _).mpr
          ((S.w937407 i _).mp (w352790 hres hB w062432 D w387345 (i + 1) hi y)).1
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

theorem w675947
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453) :
    AlgebraicGeometry.Smooth
      ((D.w386473 (w567758 hres w062432)).w440371 t ≫
        w315840 k Y w864074 D (w567758 hres w062432) t) := by
  have hP : (D.w386473 (w567758 hres w062432)).w065347 t
      = w315840 k Y w864074 D (w567758 hres w062432) t := rfl
  rw [← hP]
  exact w291430 hres hB w062432 D w387345 t ht

theorem w474997
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    {C₁ C₂ : Set ↥((D.w386473 (w567758 hres w062432)).w917469 t)}
    (h₁ : C₁ ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (h₂ : C₂ ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (w713276 : C₁ ≠ C₂) :
    Disjoint C₁ C₂ :=
  w947660.w594767 k _ _
    (w675947 hres hB w062432 D w387345 t ht) C₁ h₁ C₂ h₂ w713276

theorem w959139
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    {C : Set ↥((D.w386473 (w567758 hres w062432)).w917469 t)}
    (hC : C ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t)) :
    IsClopen C := by
  have w832062 : TopologicalSpace.NoetherianSpace
      ↥((D.w386473 (w567758 hres w062432)).w917469 t) :=
    (D.w386473 (w567758 hres w062432)).w416817
      (w737462 D (w567758 hres w062432)) t ht
  have hsep : ∀ C₁ ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t),
      ∀ C₂ ∈ irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 t),
      (C₁ ∩ C₂).Nonempty → C₁ = C₂ := by
    intro C₁ h₁ C₂ h₂ hx
    by_contra w713276
    obtain ⟨x, hx₁, hx₂⟩ := hx
    exact Set.disjoint_left.mp
      (w474997 hres hB w062432 D w387345 t ht h₁ h₂ w713276) hx₁ hx₂
  have hopen : IsOpen (⋃₀ ({C} :
      Set (Set ↥((D.w386473 (w567758 hres w062432)).w917469 t)))) :=
    w947660.w902943 hsep (by
      intro C' hC'
      obtain rfl : C' = C := Set.mem_singleton_iff.mp hC'
      exact hC)
  rw [Set.sUnion_singleton] at hopen
  exact ⟨isClosed_of_mem_irreducibleComponents _ hC, hopen⟩

theorem w254843
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    (C : Set ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (w746262 : IsClosed
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C)) :
    AlgebraicGeometry.Smooth
      ((Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C, w746262⟩ :
            TopologicalSpace.Closeds
              ↥((D.w386473
                (w567758 hres w062432)).v538031 t))).subschemeι ≫
        w315840 k Y w864074 D (w567758 hres w062432) t) := by
  have hclopen : IsClopen C :=
    w959139 hres hB w062432 D w387345 t ht hC
  have w197267 : AlgebraicGeometry.Smooth
      ((D.w386473 (w567758 hres w062432)).w440371 t ≫
        w315840 k Y w864074 D (w567758 hres w062432) t) :=
    w675947 hres hB w062432 D w387345 t ht
  have w533764 : (D.w386473 (w567758 hres w062432)).w065347 t
      = w315840 k Y w864074 D (w567758 hres w062432) t := rfl
  have w012129 : AlgebraicGeometry.LocallyOfFiniteType
      ((D.w386473 (w567758 hres w062432)).w440371 t ≫
        w315840 k Y w864074 D (w567758 hres w062432) t) := by
    have h1 :=
      (D.w386473
        (w567758 hres w062432)).w084584 t ht
    rw [w947660.w534533.w292209, w533764] at h1
    exact h1
  have hsub := w947660.w935587
      ((D.w386473 (w567758 hres w062432)).w440371 t ≫
        w315840 k Y w864074 D (w567758 hres w062432) t) C hclopen
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hclopen.isClosed⟩ :
          TopologicalSpace.Closeds
            ↥((D.w386473
              (w567758 hres w062432)).w917469 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.w087276 _ _
  have : AlgebraicGeometry.IsReduced
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C, w746262⟩ :
          TopologicalSpace.Closeds
            ↥((D.w386473
              (w567758 hres w062432)).v538031 t))).subscheme :=
    AlgebraicGeometry.Scheme.IdealSheafData.w087276 _ _
  have hrange :
      Set.range ⇑((Scheme.IdealSheafData.vanishingIdeal
            (⟨C, hclopen.isClosed⟩ :
              TopologicalSpace.Closeds
                ↥((D.w386473
                  (w567758 hres w062432)).w917469 t))).subschemeι ≫
          (D.w386473 (w567758 hres w062432)).w440371 t).base
        = Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal
            (⟨⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
                C, w746262⟩ :
              TopologicalSpace.Closeds
                ↥((D.w386473
                  (w567758 hres w062432)).v538031 t))).subschemeι.base := by
    rw [Scheme.Hom.w680935, w947660.w953365,
      w947660.w953365,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal,
      AlgebraicGeometry.Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rfl
  obtain ⟨e, he⟩ := w947660.w775365 _ _ hrange
  exact w892393 e _ _ _ _ he hsub

private theorem w065731
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074) (A : w940945.{u})
    (w653377 : ∀ (s : ℕ), s ≤ (D.w386473 A).v725453 →
      ∀ y : ↥((D.w386473 A).w917469 s),
        (D.w386473 A).v462320 s (((D.w386473 A).w440371 s).base y))
    (w897345 : ∀ (s : ℕ), s ≤ (D.w386473 A).v725453 →
      ∀ C₁ C₂ : Set ↥((D.w386473 A).w917469 s),
        C₁ ∈ irreducibleComponents ↥((D.w386473 A).w917469 s) →
        C₂ ∈ irreducibleComponents ↥((D.w386473 A).w917469 s) →
        C₁ ≠ C₂ → Disjoint C₁ C₂) :
    ∀ (t : ℕ), t ≤ (D.w386473 A).v725453 →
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
    intro _ C hC w746262 x hx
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
      exact Set.disjoint_left.mp
        (w897345 0 (Nat.zero_le _) C'' C w171334.1 hC w713276) w693874 w932404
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
    intro hi C hC w746262 x hx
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
      exact w653377 (i + 1) hi y
    have hnot := (((D.w386473 A).w937407 i x).mp w476129).1
    have w289653 : ((D.w386473 A).w034668 i).base x ∈
        ⇑((D.w386473 A).w440371 i).base '' C' :=
      w534533.w132649 (D.w386473 A) i C η w647853
        C' w018422 x ⟨y, w567796, hxy⟩
    obtain ⟨V, hxV, w833412⟩ := (w783211 _ _ _).mp
      (ih (Nat.le_of_succ_le hi) C' w955584 w834627 _ w289653)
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

theorem w507336
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t ≤ (D.w386473 (w567758 hres w062432)).v725453)
    (C : Set ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (hC : C ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (w746262 : IsClosed
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C))
    (x : ↥((D.w386473 (w567758 hres w062432)).v538031 t))
    (hx : x ∈ ⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C) :
    w529250 ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t)
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨⇑((D.w386473 (w567758 hres w062432)).w440371 t).base '' C, w746262⟩ :
          TopologicalSpace.Closeds
            ↥((D.w386473 (w567758 hres w062432)).v538031 t))) x :=
  w065731 D (w567758 hres w062432)
    (fun s hs y => w352790 hres hB w062432 D w387345 s hs y)
    (fun s hs w305475 w060960 h₁ h₂ w713276 =>
      w474997 hres hB w062432 D w387345 s hs h₁ h₂ w713276)
    t ht C hC w746262 x hx

theorem w908144
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t < (D.w386473 (w567758 hres w062432)).v725453)
    (y : ↥((D.w386473 (w567758 hres w062432)).w917469 t))
    (hy : ((D.w386473 (w567758 hres w062432)).w440371 t).base y ∈
      ((((D.w386473 (w567758 hres w062432)).w558126 t).support) :
        Set ↥((D.w386473 (w567758 hres w062432)).v538031 t))) :
    y ∈ (D.w386473 (w567758 hres w062432)).w584232 t := by
  classical
  have hqc : AlgebraicGeometry.QuasiCompact w864074 := inferInstance
  refine w362167
    (D.w386473 (w567758 hres w062432)) t ?_ mem_irreducibleComponent
  rw [w534533.w920117]
  refine ⟨irreducibleComponent_mem_irreducibleComponents y, ?_⟩
  by_contra hsub
  have w485066 : irreducibleComponent y ∈
      irreducibleComponents
        ↥((D.w386473 (w567758 hres w062432)).w917469 t) :=
    irreducibleComponent_mem_irreducibleComponents y
  have w254976 : irreducibleComponent y ∉
      (D.w386473 (w567758 hres w062432)).w480388 t := by
    intro hmem
    exact hsub
      (((D.w386473 (w567758 hres w062432)).w920117 t
        (irreducibleComponent y)).1 hmem).2
  have w746262 : IsClosed (irreducibleComponent y) :=
    isClosed_of_mem_irreducibleComponents _ w485066
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober w485066.1 w746262
  have w246726 : Topology.IsClosedEmbedding
      ⇑((D.w386473 (w567758 hres w062432)).w440371 t).base :=
    (D.w386473 (w567758 hres w062432)).w654728 t
  have w729263 : IsClosed (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
      irreducibleComponent y) := w246726.isClosedMap _ w746262
  have w112284 : IsIrreducible
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
        irreducibleComponent y) := w485066.1.image _ w246726.continuous.continuousOn
  have hgim : IsGenericPoint
      (((D.w386473 (w567758 hres w062432)).w440371 t).base ξ)
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
        irreducibleComponent y) :=
    w947660.w215152 w246726 hξ
  have hxi : ((D.w386473 (w567758 hres w062432)).w440371 t).base ξ ∉
      ((((D.w386473 (w567758 hres w062432)).w558126 t).support) :
        Set ↥((D.w386473 (w567758 hres w062432)).v538031 t)) :=
    (D.w386473
      (w567758 hres w062432)).w425429 t
      (irreducibleComponent y) w485066 w254976 ξ hξ
  have w912969 : ∀ x ∈
        (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
          irreducibleComponent y),
      w529250 ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t)
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
              irreducibleComponent y, w729263⟩ :
            TopologicalSpace.Closeds
              ↥((D.w386473 (w567758 hres w062432)).v538031 t))) x := by
    intro x hx
    exact w507336 hres hB w062432 D w387345 t (le_of_lt ht)
      (irreducibleComponent y) w485066 w729263 x hx
  have w354989 : (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
        irreducibleComponent y) ⊆
      ((((w625821 k Y w864074 D (w567758 hres w062432)).ideal t).support) :
        Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)) := by
    refine w978313 w266432 _ _ _ w729263 ?_
    intro x hx
    rw [w198017]
    exact w912969 x hx
  have hnz : w947660.w378854
      ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t) :=
    w156816 (w625821 k Y w864074 D (w567758 hres w062432))
      D.w607529 t (le_of_lt ht)
  have hcomp : ∀ E ∈ irreducibleComponents
      ↥((D.w386473 (w567758 hres w062432)).v538031 t),
      ¬ E ⊆ (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
        irreducibleComponent y) := by
    intro E hE w985351
    exact (w947660.w027300 _).1 hnz E hE (w985351.trans w354989)
  have hdisj : Disjoint
      (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
        irreducibleComponent y)
      (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t,
        (E.support :
          Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t))) := by
    rw [Set.disjoint_left]
    rintro a ⟨z, hz, rfl⟩ ha
    obtain ⟨E, hE, w931121⟩ := Set.mem_iUnion₂.mp ha
    exact w991699 hres hB w062432 D w387345 t (le_of_lt ht) z E hE w931121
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
  have hp : AlgebraicGeometry.Smooth
      (w315840 k Y w864074 D (w567758 hres w062432) t) := by
    rw [w980548]
    exact w165114.w648523
      (w625821 k Y w864074 D (w567758 hres w062432)) t (le_of_lt ht)
  exact w285034
    (w315840 k Y w864074 D (w567758 hres w062432) t) hp
    ((w625821 k Y w864074 D (w567758 hres w062432)).ideal t)
    ((D.w386473 (w567758 hres w062432)).w558126 t)
    (⋃ E ∈ (w625821 k Y w864074 D (w567758 hres w062432)).boundary t,
      (E.support :
        Set ↥((w625821 k Y w864074 D (w567758 hres w062432)).v482225 t)))
    w632393
    (⇑((D.w386473 (w567758 hres w062432)).w440371 t).base ''
      irreducibleComponent y)
    w729263 w112284
    (((D.w386473 (w567758 hres w062432)).w440371 t).base ξ)
    (((D.w386473 (w567758 hres w062432)).w440371 t).base y)
    hgim ⟨y, mem_irreducibleComponent, rfl⟩
    (w254843 hres hB w062432 D w387345 t (le_of_lt ht)
      (irreducibleComponent y) w485066 w729263)
    hcomp hxi hdisj w912969 hy

end w315883

end w947660

end
