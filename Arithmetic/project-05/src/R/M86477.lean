import Mathlib
import R.M94334
import R.M25534
import R.M64701
import R.M46149
import R.M02424
import R.M86067
import R.M19847
import R.M37177
import R.M20159
import R.M31313
import R.M80076
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

noncomputable section

namespace w947660

private theorem w179613 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) :
    ∃ g : (I.comap f).subscheme ⟶ I.subscheme,
      g ≫ I.subschemeι = (I.comap f).subschemeι ≫ f ∧
        IsPullback g (I.comap f).subschemeι I.subschemeι f := by
  have w441061 : Scheme.Hom.ker (I.comap f).subschemeι
      = Scheme.Hom.ker (pullback.fst f I.subschemeι) :=
    (Scheme.IdealSheafData.ker_subschemeι _).trans rfl
  obtain ⟨u, w668339⟩ : ∃ u : (I.comap f).subscheme ⟶ pullback f I.subschemeι,
      u ≫ pullback.fst f I.subschemeι = (I.comap f).subschemeι :=
    ⟨IsClosedImmersion.lift _ _ w441061.ge, IsClosedImmersion.lift_fac _ _ w441061.ge⟩
  obtain ⟨v, w266116⟩ : ∃ v : pullback f I.subschemeι ⟶ (I.comap f).subscheme,
      v ≫ (I.comap f).subschemeι = pullback.fst f I.subschemeι :=
    ⟨IsClosedImmersion.lift _ _ w441061.le, IsClosedImmersion.lift_fac _ _ w441061.le⟩
  have huv : u ≫ v = 𝟙 _ := by
    apply (cancel_mono (I.comap f).subschemeι).1
    rw [Category.assoc, w266116, w668339, Category.id_comp]
  have hvu : v ≫ u = 𝟙 _ := by
    apply (cancel_mono (pullback.fst f I.subschemeι)).1
    rw [Category.assoc, w668339, w266116, Category.id_comp]
  have hw : (I.comap f).subschemeι ≫ f
      = (u ≫ pullback.snd f I.subschemeι) ≫ I.subschemeι := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, w668339]
  refine ⟨u ≫ pullback.snd f I.subschemeι, hw.symm, ?_⟩
  exact (IsPullback.of_iso_pullback ⟨hw⟩
    (⟨u, v, huv, hvu⟩ : (I.comap f).subscheme ≅ pullback f I.subschemeι) w668339 rfl).flip

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {k' : Type u} [Field k'] [CharZero k'] {Y' : Scheme.{u}} [AlgebraicGeometry.IsAffine Y']
  {w453090 : Y' ⟶ Spec (CommRingCat.of k')} [AlgebraicGeometry.LocallyOfFiniteType w453090]

namespace w534533

theorem w845133 (S : w534533 k Y w864074) (i : ℕ) (hi : i ≤ S.v725453) :
    TopologicalSpace.NoetherianSpace ↥(S.w917469 i) := by
  have : AlgebraicGeometry.IsNoetherian (S.v538031 i) := S.w842751 i hi
  exact S.w619952 i inferInstance

theorem w291081 (S : w534533 k Y w864074) [AlgebraicGeometry.IsReduced Y]
    (i : ℕ) (hi : i ≤ S.v725453) : AlgebraicGeometry.IsReduced (S.w917469 i) :=
  S.w602566 (fun j hj => S.w842751 j hj) i hi

end w534533

namespace w367756

variable {S : w534533 k Y w864074} {S' : w534533 k' Y' w453090}

theorem w820478 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453)
    (y : ↥(S'.w917469 j)) :
    (S'.w440371 j) y ∈ (↑(S'.w558126 j).support : Set ↥(S'.v538031 j)) ↔
      (S.w440371 (F.reindex j)) ((F.w012863 j hj.le) y) ∈
        (↑(S.w558126 (F.reindex j)).support : Set ↥(S.v538031 (F.reindex j))) := by
  have hcomp : (S.w440371 (F.reindex j)) ((F.w012863 j hj.le) y)
      = (F.w679184 j hj.le) ((S'.w440371 j) y) :=
    congrArg (fun f : S'.w917469 j ⟶ S.v538031 (F.reindex j) => f y)
      (F.w369690 j hj.le)
  rw [F.center_eq j hj, w947660.v965450, Set.mem_preimage, hcomp]

theorem w401562 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    S'.w584232 j =
      (fun x : ↥(S'.w917469 j) => (F.w012863 j hj.le) x) ⁻¹'
        S.w584232 (F.reindex j) := by
  have := F.w921367 j hj.le
  have w102701 := F.w820478 j hj
  have hclosed : IsClosed
      ((fun z : ↥(S.w917469 (F.reindex j)) => (S.w440371 (F.reindex j)) z) ⁻¹'
        (↑(S.w558126 (F.reindex j)).support : Set ↥(S.v538031 (F.reindex j)))) := by
    rw [← w947660.v965450]
    exact ((S.w558126 (F.reindex j)).comap (S.w440371 (F.reindex j))).support.2
  refine Set.ext fun x => ?_
  simp only [Set.mem_preimage, S'.w938959 j, S.w938959 (F.reindex j), Set.mem_sUnion]
  constructor
  · rintro ⟨C', hC', w298559⟩
    rw [S'.w920117] at hC'
    obtain ⟨hirr, hsub⟩ := hC'
    refine ⟨closure ((fun z : ↥(S'.w917469 j) => (F.w012863 j hj.le) z) '' C'), ?_, ?_⟩
    · rw [S.w920117]
      refine ⟨w947660.w201319 _ hirr, ?_⟩
      rw [Set.image_subset_iff]
      refine closure_minimal ?_ hclosed
      rintro _ ⟨y, hy, rfl⟩
      exact (w102701 y).1 (hsub ⟨y, hy, rfl⟩)
    · exact subset_closure ⟨x, w298559, rfl⟩
  · rintro ⟨C, hC, hxC⟩
    rw [S.w920117] at hC
    obtain ⟨hirr, hsub⟩ := hC
    obtain ⟨C', w378704, w298559, w005232⟩ :=
      (w947660.w592859 (F.w012863 j hj.le) hirr x).1 hxC
    refine ⟨C', ?_, w298559⟩
    rw [S'.w920117]
    refine ⟨w378704, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    refine (w102701 y).2 ?_
    have hgy : (F.w012863 j hj.le) y ∈ C := by
      rw [← w005232]
      exact subset_closure ⟨y, hy, rfl⟩
    exact hsub ⟨_, hgy, rfl⟩

theorem w269909 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    (↑(S'.w355446 j) : Set ↥(S'.w917469 j)) =
      (fun x : ↥(S'.w917469 j) => (F.w012863 j hj.le) x) ⁻¹'
        (↑(S.w355446 (F.reindex j)) : Set ↥(S.w917469 (F.reindex j))) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.w917469 j) :=
    S'.w845133 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.w917469 (F.reindex j)) :=
    S.w845133 (F.reindex j) (F.w187265 hj.le)
  rw [S'.w175597 j, S.w175597 (F.reindex j), F.w401562 j hj]

theorem w776130 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    S'.w656670 j = (S.w656670 (F.reindex j)).comap (F.w012863 j hj.le) := by
  have : TopologicalSpace.NoetherianSpace ↥(S'.w917469 j) :=
    S'.w845133 j hj.le
  have : TopologicalSpace.NoetherianSpace ↥(S.w917469 (F.reindex j)) :=
    S.w845133 (F.reindex j) (F.w187265 hj.le)
  have := S'.w291081 j hj.le
  have := S.w291081 (F.reindex j) (F.w187265 hj.le)
  have := F.w921367 j hj.le
  have hS : S.w480388 (F.reindex j) ⊆
      irreducibleComponents ↥(S.w917469 (F.reindex j)) :=
    fun C hC => ((S.w920117 (F.reindex j) C).1 hC).1
  have w512847 : (↑(S.w355446 (F.reindex j)) : Set ↥(S.w917469 (F.reindex j)))
      = ⋃₀ S.w480388 (F.reindex j) := by
    rw [S.w175597 (F.reindex j)]
    exact S.w938959 (F.reindex j)
  have hZ' : (↑(S'.w355446 j) : Set ↥(S'.w917469 j))
      = ⇑(F.w012863 j hj.le).base ⁻¹' (⋃₀ S.w480388 (F.reindex j)) := by
    have h := F.w269909 j hj
    rw [S.w175597 (F.reindex j), S.w938959 (F.reindex j)] at h
    exact h
  rw [S'.w814144 j, S.w814144 (F.reindex j)]
  exact (w984104 (F.w012863 j hj.le)
    (S := S.w480388 (F.reindex j)) (Z := S.w355446 (F.reindex j))
    (Z' := S'.w355446 j) hS w512847 hZ').symm

theorem w501346 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    ∃ g : S'.w461403 j ⟶ S.w461403 (F.reindex j),
      g ≫ S.w715223 (F.reindex j) = S'.w715223 j ≫ F.w012863 j hj.le ∧
        IsPullback g (S'.w715223 j) (S.w715223 (F.reindex j)) (F.w012863 j hj.le) := by
  have key : ∀ J : (S'.w917469 j).IdealSheafData,
      J = (S.w656670 (F.reindex j)).comap (F.w012863 j hj.le) →
      ∃ g : J.subscheme ⟶ (S.w656670 (F.reindex j)).subscheme,
        g ≫ (S.w656670 (F.reindex j)).subschemeι =
            J.subschemeι ≫ F.w012863 j hj.le ∧
          IsPullback g J.subschemeι (S.w656670 (F.reindex j)).subschemeι
            (F.w012863 j hj.le) := by
    rintro J rfl
    exact w179613 _ _
  exact key (S'.w656670 j) (F.w776130 j hj)

def w279631 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    S'.w461403 j ⟶ S.w461403 (F.reindex j) :=
  (F.w501346 j hj).choose

theorem w804108 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    F.w279631 j hj ≫ S.w715223 (F.reindex j) =
      S'.w715223 j ≫ F.w012863 j hj.le :=
  (F.w501346 j hj).choose_spec.1

theorem w837808 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) {Z : Scheme.{u}}
    (h : S.w917469 (F.reindex j) ⟶ Z) :
    F.w279631 j hj ≫ S.w715223 (F.reindex j) ≫ h =
      S'.w715223 j ≫ F.w012863 j hj.le ≫ h := by
  rw [← Category.assoc, F.w804108 j hj, Category.assoc]

theorem w560132 (F : w367756 S S') [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.IsReduced Y'] (j : ℕ) (hj : j < S'.v725453) :
    IsPullback (F.w279631 j hj) (S'.w715223 j) (S.w715223 (F.reindex j))
      (F.w012863 j hj.le) :=
  (F.w501346 j hj).choose_spec.2

theorem w128251 (F : w367756 S S') (j : ℕ) (hj : j < S'.v725453) :
    S'.w893339 j = (F.w012863 j hj.le) ⁻¹ᵁ (S.w893339 (F.reindex j)) := by
  refine TopologicalSpace.Opens.ext ?_
  have h1 : (↑(S'.w893339 j) : Set ↥(S'.w917469 j))
      = (↑(S'.w355446 j) : Set ↥(S'.w917469 j))ᶜ := S'.w591710 j
  have h2 : (↑((F.w012863 j hj.le) ⁻¹ᵁ (S.w893339 (F.reindex j)))
        : Set ↥(S'.w917469 j))
      = (fun x : ↥(S'.w917469 j) => (F.w012863 j hj.le) x) ⁻¹'
        (↑(S.w893339 (F.reindex j)) : Set ↥(S.w917469 (F.reindex j))) := rfl
  rw [h1, h2, S.w591710 (F.reindex j), Set.preimage_compl,
    F.w269909 j hj]

theorem w087404 (F : w367756 S S') (s : ℕ) (hs : s < S.v725453)
    (w585681 : ∀ j, j < S'.v725453 → F.reindex j ≠ s) (P : Scheme.{u})
    (q : P ⟶ S.w461403 s) (p : P ⟶ S'.w210473)
    (hcomm : q ≫ S.w715223 s ≫ S.w440371 s ≫ S.w481659.w011900 s = p ≫ F.w664440) :
    IsEmpty ↥P := by
  have : TopologicalSpace.NoetherianSpace ↥(S.w917469 s) :=
    S.w845133 s hs.le
  constructor
  intro x
  have w785700 : (q ≫ S.w715223 s ≫ S.w440371 s) ≫ S.w481659.w011900 s = p ≫ F.w664440 := by
    simp only [Category.assoc]
    exact hcomm
  have hpb := IsPullback.of_hasPullback (S.w481659.w011900 s) F.w664440
  have hcomap := F.w373990 s hs w585681
    (pullback (S.w481659.w011900 s) F.w664440)
    (pullback.fst (S.w481659.w011900 s) F.w664440)
    (pullback.snd (S.w481659.w011900 s) F.w664440) hpb
  have hwf : hpb.lift _ _ w785700 ≫ pullback.fst (S.w481659.w011900 s) F.w664440
      = q ≫ S.w715223 s ≫ S.w440371 s := hpb.lift_fst _ _ w785700
  have w167635 : (pullback.fst (S.w481659.w011900 s) F.w664440) ((hpb.lift _ _ w785700) x)
      = (S.w440371 s) ((S.w715223 s) (q x)) :=
    congrArg (fun f : P ⟶ S.v538031 s => f x) hwf
  have hfl : (S.w715223 s) (q x) ∈ S.w584232 s := by
    have h1 : (S.w715223 s) (q x) ∈ (↑(S.w656670 s).support : Set ↥(S.w917469 s)) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨q x, rfl⟩
    rw [S.w814144 s] at h1
    have h2 := (Scheme.IdealSheafData.coe_support_vanishingIdeal (S.w355446 s)).le h1
    rw [S.w175597 s] at h2
    exact h2
  have hmem : (S.w440371 s) ((S.w715223 s) (q x)) ∈
      (↑(S.w558126 s).support : Set ↥(S.v538031 s)) :=
    S.w392781 s ⟨_, hfl, rfl⟩
  have w145499 : (hpb.lift _ _ w785700) x ∈ (↑((S.w558126 s).comap
      (pullback.fst (S.w481659.w011900 s) F.w664440)).support
        : Set ↥(pullback (S.w481659.w011900 s) F.w664440)) := by
    rw [w947660.v965450, Set.mem_preimage, w167635]
    exact hmem
  rw [hcomap] at w145499
  simp at w145499

end w367756

end w947660

end
