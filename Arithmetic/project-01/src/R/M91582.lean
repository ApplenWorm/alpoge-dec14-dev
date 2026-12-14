import Mathlib
import R.M94334
import R.M25534
import R.M66304
import R.M97060
import R.M62918
import R.M29553
import R.M88821
import R.M17658
import R.M65300
import R.M12810
import R.M60657
import R.M10459
import R.M91027
import R.M17238
import R.M01475
import R.M19847
import R.M75610
import R.M37177
import R.M20159
import R.M31313
import R.M80076

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w953365 {X : Scheme.{u}} (I : X.IdealSheafData) :
    Set.range ⇑I.subschemeι.base = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
  rw [Scheme.IdealSheafData.range_subschemeι]

private theorem w646932 {W : Scheme.{u}} (Z : TopologicalSpace.Closeds ↥W)
    (x : ↥W) (hx : x ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support) : x ∈ (Z : Set ↥W) := by
  have h2 : x ∈ (((Scheme.IdealSheafData.vanishingIdeal Z).support :
      TopologicalSpace.Closeds ↥W) : Set ↥W) := hx
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal] at h2
  exact h2

private theorem w778558 {A W : Scheme.{u}} (f : A ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsReduced A]
    (K : TopologicalSpace.Closeds ↥W)
    (hK : (K : Set ↥W) = closure (Set.range ⇑f.base))
    (hle : Scheme.Hom.ker f ≤ Scheme.IdealSheafData.vanishingIdeal K) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ≅ A,
      e.hom ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
  have hrange : Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base
      = (K : Set ↥W) := by
    rw [w953365, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hle' : Scheme.Hom.ker f
      ≤ Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal K).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact hle
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (Scheme.IdealSheafData.vanishingIdeal K).subscheme ⟶ A,
      ψ ≫ f = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι :=
    ⟨IsClosedImmersion.lift f (Scheme.IdealSheafData.vanishingIdeal K).subschemeι hle',
      IsClosedImmersion.lift_fac _ _ hle'⟩
  have w978605 : ∀ x, f.base (ψ.base x)
      = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x := by
    intro x
    show (ψ ≫ f).base x = (Scheme.IdealSheafData.vanishingIdeal K).subschemeι.base x
    rw [hψ]
  have hinj : Function.Injective ⇑f.base := f.isEmbedding.injective
  have hsurj : Function.Surjective ⇑ψ.base := by
    intro a
    have h1 : f.base a ∈ (K : Set ↥W) := by
      rw [hK]
      exact subset_closure (Set.mem_range_self a)
    rw [← hrange] at h1
    obtain ⟨y, hy⟩ := h1
    exact ⟨y, hinj (by rw [w978605 y]; exact hy)⟩
  have w640354 : Set.range ⇑ψ.base = (Set.univ : Set ↥A) := hsurj.range_eq
  have : IsPreimmersion (ψ ≫ f) := by rw [hψ]; infer_instance
  have : IsPreimmersion ψ := IsPreimmersion.of_comp ψ f
  have : IsClosedImmersion ψ :=
    IsClosedImmersion.of_isPreimmersion ψ (by rw [w640354]; exact isClosed_univ)
  have w441061 : Scheme.Hom.ker ψ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, w640354, closure_univ]
    simp
  have : IsIso ψ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr w441061
  exact ⟨asIso ψ, hψ⟩

theorem w775365 {A B W : Scheme.{u}} (f : A ⟶ W) (g : B ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] [AlgebraicGeometry.IsClosedImmersion g]
    [AlgebraicGeometry.IsReduced A] [AlgebraicGeometry.IsReduced B]
    (h : Set.range ⇑f.base = Set.range ⇑g.base) :
    ∃ e : A ≅ B, e.hom ≫ g = f := by
  have hA : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑f.base) :=
    Scheme.Hom.support_ker f
  have hB : ((Scheme.Hom.ker f).support : Set ↥W) = closure (Set.range ⇑g.base) := by
    rw [Scheme.Hom.support_ker f, h]
  have w000213 : (Scheme.Hom.ker g).support = (Scheme.Hom.ker f).support :=
    TopologicalSpace.Closeds.ext (by rw [Scheme.Hom.support_ker g, hB])
  obtain ⟨e₁, he₁⟩ := w778558 f (Scheme.Hom.ker f).support hA
    (by rw [Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  obtain ⟨e₂, he₂⟩ := w778558 g (Scheme.Hom.ker f).support hB
    (by rw [← w000213, Scheme.IdealSheafData.vanishingIdeal_support]
        exact Scheme.IdealSheafData.le_radical _)
  refine ⟨e₁.symm ≪≫ e₂, ?_⟩
  have hcomp : (e₁.symm ≪≫ e₂).hom = e₁.inv ≫ e₂.hom := rfl
  rw [hcomp, Category.assoc, he₂, ← he₁, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem w871718 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] :
    ∀ i ≤ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453,
      AlgebraicGeometry.IsNoetherian ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i) := by
  intro i hi
  have h := w534533.w842751
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w386473 i hi
  rw [w322038.w458812] at h
  exact h

private theorem w833055 {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J)
    (x : ↥X) (hx : x ∈ J.support) : x ∈ I.support :=
  (w344998 I x).mp
    (w375977 h 1 ((w344998 J x).mpr hx))

private theorem w471980 {X : Scheme.{u}} (I J : X.IdealSheafData) (x : ↥X) :
    x ∈ (I * J).support ↔ x ∈ I.support ∨ x ∈ J.support := by
  have h : (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X)
      = ((I.support : TopologicalSpace.Closeds ↥X) : Set ↥X)
        ∪ ((J.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    simp
  constructor
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((I * J).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [h]
      exact hx
    exact h2

private theorem w987728 {X Z : Scheme.{u}} (f : X ⟶ Z) (I : Z.IdealSheafData) (x : ↥X) :
    x ∈ (I.comap f).support ↔ ⇑f.base x ∈ I.support := by
  constructor
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := hx
    rw [w799235] at h
    exact h
  · intro hx
    have h : x ∈ ((((I.comap f)).support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
      rw [w799235]
      exact hx
    exact h

private theorem w794639 {α : Type*} [TopologicalSpace α] {ι : Type*}
    {s : Set α} (hs : IsIrreducible s) (g : ι → Set α) :
    ∀ L : List ι, (∀ t ∈ L, IsClosed (g t)) → s ⊆ (⋃ t ∈ L, g t) → ∃ t ∈ L, s ⊆ g t := by
  intro L
  induction L with
  | nil =>
      intro _ hsub
      obtain ⟨x, hx⟩ := hs.nonempty
      obtain ⟨t, ht, -⟩ := Set.mem_iUnion₂.mp (hsub hx)
      simp at ht
  | cons a L ih =>
      intro w005232 hsub
      have w117265 : s ⊆ g a ∪ ⋃ t ∈ L, g t := by
        intro z hz
        obtain ⟨t, ht, hzt⟩ := Set.mem_iUnion₂.mp (hsub hz)
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact Or.inl hzt
        · exact Or.inr (Set.mem_biUnion ht' hzt)
      have w386654 : IsClosed (g a) := w005232 a (List.mem_cons.mpr (Or.inl rfl))
      have w260919 : IsClosed (⋃ t ∈ L, g t) :=
        Set.Finite.isClosed_biUnion L.finite_toSet
          (fun t ht => w005232 t (List.mem_cons.mpr (Or.inr ht)))
      rcases isPreirreducible_iff_isClosed_union_isClosed.mp hs.2 _ _ w386654 w260919 w117265 with h | h
      · exact ⟨a, List.mem_cons.mpr (Or.inl rfl), h⟩
      · obtain ⟨t, ht, w082701⟩ := ih (fun t ht => w005232 t (List.mem_cons.mpr (Or.inr ht))) h
        exact ⟨t, List.mem_cons.mpr (Or.inr ht), w082701⟩

private theorem w225941 {X' X : Scheme.{u}}
    [TopologicalSpace.NoetherianSpace ↥X'] (π : X' ⟶ X) (Z J : X.IdealSheafData) :
    AlgebraicGeometry.QuasiCompact (w126596 π Z J) := by
  have : AlgebraicGeometry.IsPreimmersion (w126596 π Z J) := by
    rw [w946048]
    infer_instance
  refine ⟨fun U _ _ => ?_⟩
  refine ((w126596 π Z J).isEmbedding.isInducing.isCompact_iff).mpr ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

private theorem w337744 {X' X : Scheme.{u}} (π : X' ⟶ X)
    (Z J : X.IdealSheafData)
    (hqc : AlgebraicGeometry.QuasiCompact (w126596 π Z J)) (x : ↥X')
    (h1 : ⇑π.base x ∈ J.support) (h2 : ⇑π.base x ∉ Z.support) :
    x ∈ (w138317 π Z J).support := by
  have := hqc
  have hxr : x ∈ Set.range ⇑(J.comap π).subschemeι.base := by
    rw [w953365]
    exact (w987728 π J x).mpr h1
  obtain ⟨y, hy⟩ := hxr
  have h3 : ⇑(J.comap π).subschemeι.base y ∉ (Z.comap π).support := by
    intro hc
    have h5 := (w987728 π Z _).mp hc
    rw [hy] at h5
    exact h2 h5
  have hyo : y ∈ w245724 π Z J := by
    rw [w195687]
    have h4 : ⇑(J.comap π).subschemeι.base y
        ∉ ((((Z.comap π)).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := h3
    exact h4
  have hyr : y ∈ Set.range ⇑(w245724 π Z J).ι.base := by
    have w742647 : Set.range ⇑(w245724 π Z J).ι.base
        = ((w245724 π Z J : (J.comap π).subscheme.Opens) :
            Set ↥(J.comap π).subscheme) := (w245724 π Z J).range_ι
    rw [w742647]
    exact hyo
  obtain ⟨y', hy'⟩ := hyr
  have hcomp : ⇑(w126596 π Z J).base y' = x := by
    rw [w946048]
    show ⇑(J.comap π).subschemeι.base (⇑(w245724 π Z J).ι.base y') = x
    rw [hy', hy]
  have hfin : x ∈ ((((w138317 π Z J)).support : TopologicalSpace.Closeds ↥X')
      : Set ↥X') := by
    rw [w213005, Scheme.Hom.support_ker]
    exact subset_closure ⟨y', hcomp⟩
  exact hfin

private def w468384 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (j : ℕ) :
    (S.v538031 j).IdealSheafData :=
  S.w047417.ideal j

private theorem w050481 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (j : ℕ)
    (hj : j < S.v725453) :
    w642662 (S.w034668 j) (S.w558126 j) * w468384 S (j + 1)
      = (w468384 S j).comap (S.w034668 j) :=
  S.w047417.w723795 j hj

private theorem w755355 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (j : ℕ)
    (hj : j < S.v725453) : w468384 S j ≤ S.w558126 j :=
  (w298017 _ _).mp (S.w047417.w589360 j hj)

private theorem w728793 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (j : ℕ)
    (hj : j < S.v725453) :
    S.v064836 (j + 1)
      = List.map (w138317 (S.w034668 j) (S.w558126 j)) (S.v064836 j)
        ++ [w642662 (S.w034668 j) (S.w558126 j)] :=
  S.w047417.w014886 j hj

private theorem w794583 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) (j : ℕ)
    (x : ↥(S.v538031 j)) :
    x ∈ Set.range ⇑(S.w440371 j).base ↔ x ∈ (S.w673570 j).support := by
  have h : Set.range ⇑(S.w440371 j).base
      = (((S.w673570 j).support : TopologicalSpace.Closeds ↥(S.v538031 j))
          : Set ↥(S.v538031 j)) := by
    rw [S.w856273 j]
    exact w953365 _
  constructor
  · intro hx
    have h2 : x ∈ Set.range ⇑(S.w440371 j).base := hx
    rw [h] at h2
    exact h2
  · intro hx
    have h2 : x ∈ (((S.w673570 j).support : TopologicalSpace.Closeds ↥(S.v538031 j))
        : Set ↥(S.v538031 j)) := hx
    rw [← h] at h2
    exact h2

private theorem w032199 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hbase : ∀ x : ↥(S.v538031 0), x ∈ (w468384 S 0).support →
      x ∈ Set.range ⇑(S.w440371 0).base) :
    ∀ j ≤ S.v725453, ∀ x : ↥(S.v538031 j), x ∈ (w468384 S j).support →
      x ∈ Set.range ⇑(S.w440371 j).base ∨ ∃ E ∈ S.v064836 j, x ∈ E.support := by
  intro j
  induction j with
  | zero =>
      intro _ x hx
      exact Or.inl (hbase x hx)
  | succ j ih =>
      intro hj x hx
      have w350317 : j < S.v725453 := hj
      have w679712 : AlgebraicGeometry.IsNoetherian (S.v538031 (j + 1)) := hN (j + 1) hj
      have w273716 : TopologicalSpace.NoetherianSpace ↥(S.v538031 (j + 1)) := inferInstance
      have hxp : x ∈ (w642662 (S.w034668 j) (S.w558126 j)
          * w468384 S (j + 1)).support :=
        (w471980 (w642662 (S.w034668 j) (S.w558126 j))
          (w468384 S (j + 1)) x).mpr (Or.inr hx)
      rw [w050481 S j w350317] at hxp
      have hx1 : ⇑(S.w034668 j).base x ∈ (w468384 S j).support :=
        (w987728 (S.w034668 j) (w468384 S j) x).mp hxp
      by_cases w647923 : x ∈ (w642662 (S.w034668 j) (S.w558126 j)).support
      · have w632446 : w642662 (S.w034668 j) (S.w558126 j) ∈ S.v064836 (j + 1) := by
          rw [w728793 S j w350317]
          simp
        exact Or.inr ⟨_, w632446, w647923⟩
      · have hnc : ⇑(S.w034668 j).base x ∉ (S.w558126 j).support := by
          intro hc
          apply w647923
          have w911673 : x ∈ ((S.w558126 j).comap (S.w034668 j)).support :=
            (w987728 (S.w034668 j) (S.w558126 j) x).mpr hc
          rw [w319826]
          exact w911673
        rcases ih (le_of_lt w350317) (⇑(S.w034668 j).base x) hx1 with hA | ⟨E, hE, hxE⟩
        · refine Or.inl ?_
          have h1 : ⇑(S.w034668 j).base x ∈ (S.w673570 j).support :=
            (w794583 S j _).mp hA
          have h2 := w337744 (S.w034668 j) (S.w558126 j)
            (S.w673570 j)
            (w225941 (S.w034668 j) (S.w558126 j)
              (S.w673570 j)) x h1 hnc
          refine (w794583 S (j + 1) x).mpr ?_
          rw [S.w582917 j]
          exact h2
        · have w632446 : w138317 (S.w034668 j) (S.w558126 j) E
              ∈ S.v064836 (j + 1) := by
            rw [w728793 S j w350317]
            simp only [List.mem_append, List.mem_map]
            exact Or.inl ⟨E, hE, rfl⟩
          have w145499 := w337744 (S.w034668 j) (S.w558126 j) E
            (w225941 (S.w034668 j) (S.w558126 j) E) x hxE hnc
          exact Or.inr ⟨_, w632446, w145499⟩

private theorem w836164 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074)
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hsupp : ∀ j ≤ S.v725453, ∀ x : ↥(S.v538031 j), x ∈ (w468384 S j).support →
      x ∈ Set.range ⇑(S.w440371 j).base ∨ ∃ E ∈ S.v064836 j, x ∈ E.support)
    (w062960 : ∀ j ≤ S.v725453, ∀ C ∈ irreducibleComponents ↥(S.w917469 j), ∀ E ∈ S.v064836 j,
      ¬ (⇑(S.w440371 j).base '' C ⊆
        ((E.support : TopologicalSpace.Closeds ↥(S.v538031 j)) : Set ↥(S.v538031 j)))) :
    S.w831408 := by
  intro i hi
  have w451192 : AlgebraicGeometry.IsNoetherian (S.v538031 i) := hN i hi.le
  have w952596 : TopologicalSpace.NoetherianSpace ↥(S.v538031 i) := inferInstance
  have w631487 : TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
    S.w619952 i w952596
  have w086187 : AlgebraicGeometry.Smooth
      ((S.w558126 i).subschemeι ≫ S.w065347 i) := S.w047417.w138301 i hi
  have w035102 : AlgebraicGeometry.IsReduced (S.w558126 i).subscheme :=
    w555145 ((S.w558126 i).subschemeι ≫ S.w065347 i) w086187
  have w493987 : TopologicalSpace.NoetherianSpace ↥(S.w558126 i).subscheme := inferInstance
  have w172281 : Set.range ⇑(S.w440371 i).base
      = (((S.w673570 i).support : TopologicalSpace.Closeds ↥(S.v538031 i))
          : Set ↥(S.v538031 i)) := by
    rw [S.w856273 i]
    exact w953365 _
  have w261806 : Set.range ⇑((S.w558126 i).subschemeι).base
      = (((S.w558126 i).support : TopologicalSpace.Closeds ↥(S.v538031 i))
          : Set ↥(S.v538031 i)) :=
    w953365 _
  have hdom : ∀ x : ↥(S.w558126 i).subscheme,
      IsDomain (((S.w558126 i).subscheme).presheaf.stalk x) := fun x =>
    w675935 ((S.w558126 i).subschemeι ≫ S.w065347 i) w086187 x
  have w300138 : ⇑(S.w440371 i).base '' S.w584232 i
      ⊆ Set.range ⇑((S.w558126 i).subschemeι).base := by
    rw [w261806]
    exact S.w392781 i
  have w839436 : IsClosed (Set.range ⇑(S.w440371 i).base ∪
      ⋃ E ∈ S.v064836 i,
        ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i))) := by
    refine IsClosed.union ?_ ?_
    · rw [w172281]
      exact ((S.w673570 i).support).2
    · exact Set.Finite.isClosed_biUnion (S.v064836 i).finite_toSet (fun E _ => (E.support).2)
  have hcomp : ∀ C ∈ S.w480388 i,
      ⇑((S.w558126 i).subschemeι).base ⁻¹' (⇑(S.w440371 i).base '' C)
        ∈ irreducibleComponents ↥(S.w558126 i).subscheme := by
    intro C hC
    obtain ⟨w968920, w535141⟩ := (S.w920117 i C).mp hC
    have w102701 : IsIrreducible (⇑(S.w440371 i).base '' C) :=
      w968920.1.image _ ((S.w440371 i).continuous).continuousOn
    have w922835 : ⇑(S.w440371 i).base '' C
        ⊆ Set.range ⇑((S.w558126 i).subschemeι).base := by
      rw [w261806]
      exact w535141
    refine ⟨w459638
      ((S.w558126 i).subschemeι.isEmbedding) w102701 w922835, ?_⟩
    intro s hs hKs
    have w958782 : ⇑((S.w558126 i).subschemeι).base ''
        (⇑((S.w558126 i).subschemeι).base ⁻¹' (⇑(S.w440371 i).base '' C))
        = ⇑(S.w440371 i).base '' C := Set.image_preimage_eq_of_subset w922835
    have w857105 : IsIrreducible (closure (⇑((S.w558126 i).subschemeι).base '' s)) :=
      (hs.image _ (((S.w558126 i).subschemeι).continuous).continuousOn).closure
    have w173879 : ⇑(S.w440371 i).base '' C
        ⊆ closure (⇑((S.w558126 i).subschemeι).base '' s) := by
      rw [← w958782]
      exact (Set.image_mono hKs).trans subset_closure
    have w163550 : ⇑((S.w558126 i).subschemeι).base '' s
        ⊆ Set.range ⇑(S.w440371 i).base ∪
          ⋃ E ∈ S.v064836 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i)) := by
      intro z hz
      obtain ⟨w, -, rfl⟩ := hz
      have h1 : ⇑((S.w558126 i).subschemeι).base w ∈ (S.w558126 i).support := by
        have h0 : ⇑((S.w558126 i).subschemeι).base w
            ∈ (((S.w558126 i).support : TopologicalSpace.Closeds ↥(S.v538031 i))
                : Set ↥(S.v538031 i)) := by
          rw [← w261806]
          exact Set.mem_range_self w
        exact h0
      have h2 : ⇑((S.w558126 i).subschemeι).base w ∈ (w468384 S i).support :=
        w833055 (w755355 S i hi) _ h1
      rcases hsupp i hi.le _ h2 with hA | ⟨E, hE, hxE⟩
      · exact Or.inl hA
      · exact Or.inr (Set.mem_biUnion hE hxE)
    have w174419 : closure (⇑((S.w558126 i).subschemeι).base '' s)
        ⊆ Set.range ⇑(S.w440371 i).base ∪
          ⋃ E ∈ S.v064836 i,
            ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i)) :=
      (IsClosed.closure_subset_iff w839436).mpr w163550
    rcases isPreirreducible_iff_isClosed_union_isClosed.mp w857105.2 _ _
        (by rw [w172281]; exact ((S.w673570 i).support).2)
        (Set.Finite.isClosed_biUnion (S.v064836 i).finite_toSet (fun E _ => (E.support).2))
        w174419 with w869464 | w869464
    · have hG := w968920.2
        (w459638 ((S.w440371 i).isEmbedding) w857105 w869464)
        (fun z hz => w173879 (Set.mem_image_of_mem _ hz))
      have w807590 : closure (⇑((S.w558126 i).subschemeι).base '' s)
          ⊆ ⇑(S.w440371 i).base '' C := by
        rw [← Set.image_preimage_eq_of_subset w869464]
        exact Set.image_mono hG
      intro z hz
      exact w807590 (subset_closure (Set.mem_image_of_mem _ hz))
    · obtain ⟨E, hE, hFE⟩ := w794639 w857105
        (fun E : (S.v538031 i).IdealSheafData =>
          ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i)))
        (S.v064836 i) (fun E _ => (E.support).2) w869464
      exact ((w062960 i hi.le C w968920 E hE) (w173879.trans hFE)).elim
  have w632392 : ⇑((S.w558126 i).subschemeι).base ⁻¹'
      (⇑(S.w440371 i).base '' S.w584232 i)
      = ⋃₀ ((fun C : Set ↥(S.w917469 i) =>
          ⇑((S.w558126 i).subschemeι).base ⁻¹' (⇑(S.w440371 i).base '' C))
            '' S.w480388 i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨w, hw, hwz⟩ := hz
      rw [S.w938959 i] at hw
      obtain ⟨C, hC, w932404⟩ := hw
      exact ⟨_, ⟨C, hC, rfl⟩, ⟨w, w932404, hwz⟩⟩
    · intro hz
      obtain ⟨t, ⟨C, hC, rfl⟩, hzt⟩ := hz
      obtain ⟨w, w932404, hwz⟩ := hzt
      refine ⟨w, ?_, hwz⟩
      rw [S.w938959 i]
      exact ⟨C, hC, w932404⟩
  have w263691 : IsOpen (⇑((S.w558126 i).subschemeι).base ⁻¹'
      (⇑(S.w440371 i).base '' S.w584232 i)) := by
    rw [w632392]
    refine w720964 _ ?_
    · intro w381933 w796781 W hW w811970
      obtain ⟨C, hC, rfl⟩ := w796781
      rw [Set.disjoint_left]
      intro z w922698 hz2
      have w074032 := w906479 _ hdom (hcomp C hC) hW w922698 hz2
      refine w811970 ?_
      rw [← w074032]
      exact ⟨C, hC, rfl⟩
  have w717024 : Topology.IsClosedEmbedding ⇑(S.w440371 i).base := by
    refine ⟨(S.w440371 i).isEmbedding, ?_⟩
    rw [w172281]
    exact ((S.w673570 i).support).2
  have w014740 : IsClosed (⇑((S.w558126 i).subschemeι).base ⁻¹'
      (⇑(S.w440371 i).base '' S.w584232 i)) :=
    (w717024.isClosedMap _ (S.w637376 i)).preimage
      ((S.w558126 i).subschemeι).continuous
  obtain ⟨U, w732625⟩ : ∃ U : ((S.w558126 i).subscheme).Opens,
      (U : Set ↥(S.w558126 i).subscheme)
        = ⇑((S.w558126 i).subschemeι).base ⁻¹'
          (⇑(S.w440371 i).base '' S.w584232 i) :=
    ⟨⟨_, w263691⟩, rfl⟩
  have w260919 : IsClosed ((U : Set ↥(S.w558126 i).subscheme)) := by
    rw [w732625]
    exact w014740
  have : AlgebraicGeometry.IsClosedImmersion U.ι :=
    Scheme.Opens.w933296 U w260919
  have : AlgebraicGeometry.IsReduced (S.w656670 i).subscheme := by
    rw [S.w814144 i]
    exact Scheme.IdealSheafData.w087276 _ _
  have w699194 : Set.range ⇑(S.w715223 i).base = S.w584232 i := by
    have h1 : Set.range ⇑(S.w715223 i).base
        = (((S.w656670 i).support : TopologicalSpace.Closeds ↥(S.w917469 i))
            : Set ↥(S.w917469 i)) := w953365 _
    rw [h1, S.w814144 i, Scheme.IdealSheafData.coe_support_vanishingIdeal,
      S.w175597 i]
  have hrf : Set.range ⇑(S.w715223 i ≫ S.w440371 i).base
      = ⇑(S.w440371 i).base '' S.w584232 i := by
    rw [Scheme.Hom.w680935, w699194]
  have w204459 : Set.range ⇑U.ι.base = (U : Set ↥(S.w558126 i).subscheme) := U.range_ι
  have w840286 : Set.range ⇑(U.ι ≫ (S.w558126 i).subschemeι).base
      = ⇑(S.w440371 i).base '' S.w584232 i := by
    rw [Scheme.Hom.w680935, w204459, w732625]
    exact Set.image_preimage_eq_of_subset w300138
  obtain ⟨e, he⟩ := w775365 (S.w715223 i ≫ S.w440371 i)
    (U.ι ≫ (S.w558126 i).subschemeι) (hrf.trans w840286.symm)
  exact ⟨U, w260919, e, he⟩

private theorem w756165 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType w864074]
    [AlgebraicGeometry.QuasiCompact w864074] :
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w831408 := by
  have hN := w871718 A w246726 w937731 w387345 k Y w864074
  have w375447 :
      IsClosed (Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 0).base) := by
    rw [(w322038.w657387 A w246726 w937731 w387345 k Y w864074).w856273 0, w953365]
    exact (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w673570 0).support).2
  have heq : w468384 (w322038.w657387 A w246726 w937731 w387345 k Y w864074) 0
      = Scheme.IdealSheafData.vanishingIdeal
        (⟨Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 0).base, w375447⟩ :
          TopologicalSpace.Closeds ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 0)) :=
    w315883.w722117
      (w697795 w246726 w937731 w387345 k Y w864074) A w375447
  have hbase : ∀ x : ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 0),
      x ∈ (w468384 (w322038.w657387 A w246726 w937731 w387345 k Y w864074) 0).support →
        x ∈ Set.range ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 0).base := by
    intro x hx
    rw [heq] at hx
    exact w646932 _ x hx
  refine w836164 _ hN (w032199 _ hN hbase) ?_
  intro j hj C hC E hE
  exact w315883.w685776
    (w697795 w246726 w937731 w387345 k Y w864074) A j hj C hC E hE

theorem w889160 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) :
    w468459 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _ i hi
  obtain ⟨T, w344921, e, he⟩ := w756165 A w246726 w937731 w387345 k Y w864074 i hi
  have w413063 : AlgebraicGeometry.Smooth
      (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w558126 i).subschemeι
        ≫ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w065347 i) :=
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w047417.w138301 i hi
  have : AlgebraicGeometry.IsClosedImmersion T.ι :=
    Scheme.Opens.w933296 T w344921
  have key := congrArg
    (fun m => m ≫ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w065347 i) he
  simp only [Category.assoc] at key
  rw [← key]
  infer_instance

theorem w233615 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) :
    w308387 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  exact w756165 A w246726 w937731 w387345 k Y w864074

end w947660

end
