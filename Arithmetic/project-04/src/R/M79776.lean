import Mathlib
import R.M94334
import R.M25534
import R.M98547
import R.M43716
import R.M66304
import R.M29553
import R.M88821
import R.M17658
import R.M60657
import R.M10459
import R.M91027
import R.M17238
import R.M01475
import R.M19847
import R.M75610
import R.M91582
import R.M69250
import R.M37177
import R.M20159
import R.M31313
import R.M80076
import R.M05772
import R.M64085
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w735613 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem w358465 {A B : Scheme.{u}} (f : A ⟶ B)
    [AlgebraicGeometry.IsOpenImmersion f] (x : ↥A) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x) := by
  infer_instance

namespace w322038

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  (S : w322038 k Y w864074)

private theorem w875954 {W Z : Scheme.{u}} (g : W ⟶ Z) (q : ↥W) :
    g.base q ∈ ((AlgebraicGeometry.Scheme.Hom.ker g).support : Set ↥Z) := by
  have hle : AlgebraicGeometry.Scheme.Hom.ker
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι ≤
      AlgebraicGeometry.Scheme.Hom.ker g :=
    le_of_eq (AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι _)
  have hfac : AlgebraicGeometry.IsClosedImmersion.lift
        (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle ≫
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι = g :=
    AlgebraicGeometry.IsClosedImmersion.lift_fac _ _ _
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι]
  exact ⟨(AlgebraicGeometry.IsClosedImmersion.lift
      (AlgebraicGeometry.Scheme.Hom.ker g).subschemeι g hle).base q, by
    rw [← w735613, hfac]⟩

theorem w158244 (i : ℕ) (p : ↥(S.w917469 i))
    (hp : p ∈ ((S.w893339 i : (S.w917469 i).Opens) : Set ↥(S.w917469 i)))
    (hmem : (S.w440371 i).base p ∈ ((S.w558126 i).support : Set ↥(S.v538031 i))) :
    p ∈ (((S.w531818 i).support : TopologicalSpace.Closeds ↥(S.w917469 i)) :
      Set ↥(S.w917469 i)) := by
  have hU : p ∈ S.w893339 i := hp
  have htrace : p ∈ ((S.w277288 i).support : Set ↥(S.w917469 i)) := by
    rw [S.w994380 i]
    exact Scheme.IdealSheafData.w987728.mpr hmem
  have w190203 : (⟨p, hU⟩ : ↥(S.w893339 i)) ∈
      ((((S.w277288 i).comap (S.w893339 i).ι).support :
        TopologicalSpace.Closeds ↥(S.w893339 i).toScheme) :
        Set ↥(S.w893339 i).toScheme) :=
    Scheme.IdealSheafData.w987728.mpr htrace
  rw [← AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι] at w190203
  obtain ⟨q, hq⟩ := w190203
  have w137697 := w875954
    (((S.w277288 i).comap (S.w893339 i).ι).subschemeι ≫ (S.w893339 i).ι) q
  rw [w735613, hq] at w137697
  rw [S.w007188 i]
  exact w137697

private theorem w520780
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hopen : ∀ j < S.v725453, IsOpen (S.w584232 j))
    (w951016 : S.w188871) :
    ∀ (i : ℕ), i ≤ S.v725453 → ∀ p : ↥(S.w917469 i),
      ¬ S.w386473.v462320 i ((S.w440371 i).base p) →
      (S.w346166 i ≫ S.w362128).base p ∈
        ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have w238911 : ∀ m, m ≤ S.v725453 → TopologicalSpace.NoetherianSpace ↥(S.v538031 m) := by
    intro m hm
    have := hN m hm
    infer_instance
  intro i
  induction i with
  | zero =>
      intro _ p hp
      exact absurd (S.w386473.w279641 _) hp
  | succ j ih =>
      intro hj p hp
      have w350317 : j < S.v725453 := Nat.lt_of_succ_le hj
      have w061180 : j ≤ S.v725453 := Nat.le_of_lt w350317
      have hnj : TopologicalSpace.NoetherianSpace ↥(S.v538031 j) := w238911 j w061180
      have w984532 : TopologicalSpace.NoetherianSpace ↥(S.w917469 j) :=
        S.w053011 j
      have w533222 : TopologicalSpace.NoetherianSpace ↥(S.v538031 (j + 1)) := w238911 (j + 1) hj
      have key : (S.w440371 j).base ((S.w630109 j).base p)
          = (S.w034668 j).base ((S.w440371 (j + 1)).base p) := by
        have h : (S.w630109 j ≫ S.w440371 j).base p
            = (S.w440371 (j + 1) ≫ S.w034668 j).base p := by
          rw [S.w744473 j]
        simpa using h
      have w127870 : (S.w346166 (j + 1) ≫ S.w362128).base p
          = (S.w346166 j ≫ S.w362128).base ((S.w630109 j).base p) := by
        simp
      rw [w127870]
      by_cases hc : (S.w034668 j).base ((S.w440371 (j + 1)).base p) ∈
          ((S.w558126 j).support : Set ↥(S.v538031 j))
      · have hfc : (S.w630109 j).base p ∈
            ((S.w893339 j : (S.w917469 j).Opens) : Set ↥(S.w917469 j)) :=
          S.w244389 j w350317 w984532 w533222 (hopen j w350317) ⟨p, rfl⟩
        have hmem : (S.w440371 j).base ((S.w630109 j).base p) ∈
            ((S.w558126 j).support : Set ↥(S.v538031 j)) := by
          rw [key]
          exact hc
        exact w951016 j w350317 ((S.w630109 j).base p)
          (S.w158244 j ((S.w630109 j).base p)
            hfc hmem)
      · refine ih w061180 ((S.w630109 j).base p) ?_
        intro w005232
        have w754823 : S.w386473.v462320 j ((S.w034668 j).base ((S.w440371 (j + 1)).base p)) := by
          rw [← key]
          exact w005232
        exact hp ((S.w386473.w937407 j ((S.w440371 (j + 1)).base p)).mpr ⟨hc, w754823⟩)

theorem w846139 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hopen : ∀ j < S.v725453, IsOpen (S.w584232 j))
    (w951016 : S.w188871)
    (i : ℕ) (hi : i ≤ S.v725453) (p : ↥(S.w917469 i))
    (hp : ¬ S.w386473.v462320 i ((S.w440371 i).base p)) :
    (S.w346166 i ≫ S.w362128).base p ∈
      ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) :=
  w520780 S hN hopen w951016 i hi p hp

private theorem w337744 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    [AlgebraicGeometry.IsLocallyNoetherian X₁] (Z D : X.IdealSheafData) (x : ↥X₁)
    (hD : π.base x ∈ ((D.support : TopologicalSpace.Closeds ↥X) : Set ↥X))
    (w512847 : π.base x ∉ ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X)) :
    x ∈ (((w947660.w138317 π Z D).support :
      TopologicalSpace.Closeds ↥X₁) : Set ↥X₁) := by
  rw [w947660.w805578 π Z D]
  exact subset_closure (Set.mem_preimage.mpr (Set.mem_sdiff_of_mem hD w512847))

private theorem w941852
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) :
    ∀ (i : ℕ), i ≤ S.w047417.length → ∀ x : ↥(S.w047417.v482225 i),
      (∀ E ∈ S.w047417.boundary i,
        x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.w047417.v482225 i)) :
          Set ↥(S.w047417.v482225 i))) →
      S.w386473.v462320 i x := by
  intro i
  induction i with
  | zero =>
      intro _ x _
      exact S.w386473.w279641 x
  | succ i ih =>
      intro hi x hx
      have hilt : i < S.w047417.length := hi
      have w162088 := S.w047417.w728793 i hilt
      have w647923 : S.w047417.w504989 i ∈ S.w047417.boundary (i + 1) := by
        rw [w162088]
        exact List.mem_append.mpr (Or.inr (List.mem_singleton_self _))
      have hnc : ((S.w047417.w058096 i).base x) ∉
          (((S.w047417.center i).support :
            TopologicalSpace.Closeds ↥(S.w047417.v482225 i)) : Set ↥(S.w047417.v482225 i)) := by
        intro hmem
        refine hx _ w647923 ?_
        rw [S.w047417.w354559 i]
        exact Scheme.IdealSheafData.w987728.mpr hmem
      refine (S.w386473.w937407 i x).mpr ⟨hnc, ?_⟩
      refine ih (Nat.le_of_succ_le hi) ((S.w047417.w058096 i).base x) ?_
      intro E hE hmem
      have w854536 : AlgebraicGeometry.IsLocallyNoetherian (S.w047417.v482225 (i + 1)) :=
        (hN (i + 1) hi).toIsLocallyNoetherian
      refine hx (w947660.w138317 (S.w047417.w058096 i) (S.w047417.center i) E)
        ?_ ?_
      · rw [w162088]
        exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨E, hE, rfl⟩))
      · exact @w337744 (S.w047417.v482225 i) (S.w047417.v482225 (i + 1))
          (S.w047417.w058096 i) w854536 (S.w047417.center i) E x hmem hnc

theorem w275861
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (i : ℕ) (hi : i ≤ S.v725453) (x : ↥(S.v538031 i))
    (hx : ∀ E ∈ S.v064836 i, x ∉ ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) :
      Set ↥(S.v538031 i))) :
    S.w386473.v462320 i x :=
  w941852 S hN i hi x hx

private theorem w918143 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (hu : CategoryTheory.IsIso u) (w573381 : CategoryTheory.IsIso v) :
    CategoryTheory.IsIso (u ≫ v) := by
  have := hu
  have := w573381
  infer_instance

private theorem w081128 {P Q R : CommRingCat.{u}} (u : P ⟶ Q) (v : Q ⟶ R)
    (w573381 : CategoryTheory.IsIso v) (huv : CategoryTheory.IsIso (u ≫ v)) :
    CategoryTheory.IsIso u := by
  have := w573381
  have := huv
  have h : u = (u ≫ v) ≫ CategoryTheory.inv v := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [h]
  infer_instance

private theorem w895636 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A)
    (hf : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap f x))
    (hfg : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (f ≫ g) x)) :
    CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap g (f.base x)) := by
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at hfg
  exact w081128 _ _ hf hfg

private theorem w557210 {A B : Scheme.{u}} (φ : A ⟶ B)
    [CategoryTheory.IsIso φ] (I J : B.IdealSheafData)
    (h : I.comap φ = J.comap φ) : I = J := by
  have h2 : (I.comap φ).comap (CategoryTheory.inv φ)
      = (J.comap φ).comap (CategoryTheory.inv φ) := by rw [h]
  rwa [← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    CategoryTheory.IsIso.inv_hom_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id,
    AlgebraicGeometry.Scheme.IdealSheafData.comap_id] at h2

private theorem w258554 {X X₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (Z D : X.IdealSheafData) [TopologicalSpace.NoetherianSpace ↥X₁] :
    (w947660.w138317 π Z D).comap (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl))
      = (D.comap (Scheme.Opens.ι Z.support.compl)).comap (π ∣_ Z.support.compl) := by
  have := (Scheme.Opens.ι (π ⁻¹ᵁ Z.support.compl)).isEmbedding.toIsInducing.noetherianSpace
  rw [w947660.w915345 π Z D]
  exact w947660.w255225 _ _

private theorem w251013 {X X₁ A₀ A₁ : Scheme.{u}} (π : X₁ ⟶ X)
    (ι₀ : A₀ ⟶ X) (ι₁ : A₁ ⟶ X₁) (m : A₁ ⟶ A₀) (V : X.Opens)
    [AlgebraicGeometry.IsClosedImmersion ι₀] [AlgebraicGeometry.IsClosedImmersion ι₁]
    [CategoryTheory.IsIso (π ∣_ V)]
    (hm : m ≫ ι₀ = ι₁ ≫ π)
    (w441061 : (AlgebraicGeometry.Scheme.Hom.ker ι₁).comap (Scheme.Opens.ι (π ⁻¹ᵁ V))
      = ((AlgebraicGeometry.Scheme.Hom.ker ι₀).comap (Scheme.Opens.ι V)).comap (π ∣_ V)) :
    AlgebraicGeometry.IsOpenImmersion (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) := by
  have w387339 : AlgebraicGeometry.IsClosedImmersion ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) :=
    inferInstance
  have w578897 := w947660.w639062 ι₁ (π ⁻¹ᵁ V)
  have w532320 := w947660.w639062 ι₀ V
  have hcomp := w947660.w375493 (ι₁ ∣_ (π ⁻¹ᵁ V)) (π ∣_ V)
  have w483550 : AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V))
      = AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V) := by
    refine w557210 (π ∣_ V) _ _ ?_
    rw [hcomp, ← w578897, w441061, w532320]
  have hle : AlgebraicGeometry.Scheme.Hom.ker (ι₀ ∣_ V)
      ≤ AlgebraicGeometry.Scheme.Hom.ker ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) := le_of_eq w483550.symm
  have hfac := AlgebraicGeometry.IsClosedImmersion.lift_fac (ι₀ ∣_ V)
    ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle
  have w668883 : CategoryTheory.IsIso (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
      ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) :=
    AlgebraicGeometry.IsClosedImmersion.isIso_of_ker_eq _ _ _ hfac w483550
  have hmono : (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
      = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
          ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ := by
    calc (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ m) ≫ ι₀
        = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (m ≫ ι₀) := CategoryTheory.Category.assoc _ _ _
      _ = Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ (ι₁ ≫ π) := by rw [hm]
      _ = (Scheme.Opens.ι (ι₁ ⁻¹ᵁ (π ⁻¹ᵁ V)) ≫ ι₁) ≫ π :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ Scheme.Opens.ι (π ⁻¹ᵁ V)) ≫ π := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (Scheme.Opens.ι (π ⁻¹ᵁ V) ≫ π) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ ((π ∣_ V) ≫ Scheme.Opens.ι V) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) ≫ Scheme.Opens.ι V :=
          (CategoryTheory.Category.assoc _ _ _).symm
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (ι₀ ∣_ V)) ≫ Scheme.Opens.ι V := by
          rw [hfac]
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ ((ι₀ ∣_ V) ≫ Scheme.Opens.ι V) :=
          CategoryTheory.Category.assoc _ _ _
      _ = (AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ (Scheme.Opens.ι (ι₀ ⁻¹ᵁ V) ≫ ι₀) := by
          rw [AlgebraicGeometry.morphismRestrict_ι]
      _ = ((AlgebraicGeometry.IsClosedImmersion.lift (ι₀ ∣_ V)
            ((ι₁ ∣_ (π ⁻¹ᵁ V)) ≫ (π ∣_ V)) hle) ≫ Scheme.Opens.ι (ι₀ ⁻¹ᵁ V)) ≫ ι₀ :=
          (CategoryTheory.Category.assoc _ _ _).symm
  have hfin := (CategoryTheory.cancel_mono ι₀).mp hmono
  rw [hfin]
  infer_instance

private theorem w237064 (j : ℕ) :
    S.w034668 j ≫ S.w065347 j = S.w065347 (j + 1) := by
  have h := w947660.w129261.w877406 S.w481659 j
  rw [w322038.w154857, w322038.w154857, h,
    CategoryTheory.Category.assoc]

private theorem w859994 (i : ℕ) :
    S.w346166 i ≫ S.w440371 0 ≫ S.w065347 0 = S.w440371 i ≫ S.w065347 i := by
  induction i with
  | zero => rw [w322038.w527903, CategoryTheory.Category.id_comp]
  | succ j ih =>
      rw [w322038.w018200, CategoryTheory.Category.assoc, ih,
        ← CategoryTheory.Category.assoc, S.w744473 j, CategoryTheory.Category.assoc,
        w237064 S j]

private theorem w345175 (i : ℕ) :
    S.w463566 i ≫ w864074 = S.w715223 i ≫ S.w440371 i ≫ S.w065347 i := by
  rw [w322038.w958157, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, w322038.w105698,
    ← w859994 S i]

private theorem w017081
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j)) (j : ℕ) :
    j ≤ S.v725453 → ∀ a : ↥(S.w917469 j),
      S.w386473.v462320 j ((S.w440371 j).base a) →
      CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap (S.w346166 j) a) := by
  induction j with
  | zero =>
      intro _ a _
      rw [w322038.w527903]
      exact w358465
        (CategoryTheory.CategoryStruct.id (S.w917469 0)) a
  | succ j ih =>
      intro hj a ha
      have w350317 : j < S.v725453 := Nat.lt_of_succ_le hj
      have w793440 : AlgebraicGeometry.IsNoetherian (S.v538031 (j + 1)) := hN (j + 1) hj
      have w679712 : TopologicalSpace.NoetherianSpace ↥(S.v538031 (j + 1)) := inferInstance
      obtain ⟨hnc, w005232⟩ := (S.w386473.w937407 j ((S.w440371 (j + 1)).base a)).mp ha
      have w278159 : a ∈ (S.w440371 (j + 1) ⁻¹ᵁ
          (S.w034668 j ⁻¹ᵁ (S.w558126 j).support.compl)) := hnc
      have hiso : CategoryTheory.IsIso
          (S.w034668 j ∣_ ((S.w558126 j).support.compl)) :=
        S.w386473.w321736 j w350317
      have w441061 : (AlgebraicGeometry.Scheme.Hom.ker (S.w440371 (j + 1))).comap
            (Scheme.Opens.ι (S.w034668 j ⁻¹ᵁ (S.w558126 j).support.compl))
          = ((AlgebraicGeometry.Scheme.Hom.ker (S.w440371 j)).comap
              (Scheme.Opens.ι ((S.w558126 j).support.compl))).comap
              (S.w034668 j ∣_ ((S.w558126 j).support.compl)) := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
          AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι, S.w557306 j]
        exact w258554 (S.w034668 j) (S.w558126 j) (S.w673570 j)
      have w642795 : AlgebraicGeometry.IsOpenImmersion
          (Scheme.Opens.ι (S.w440371 (j + 1) ⁻¹ᵁ
            (S.w034668 j ⁻¹ᵁ (S.w558126 j).support.compl)) ≫ S.w630109 j) :=
        w251013 (S.w034668 j) (S.w440371 j) (S.w440371 (j + 1))
          (S.w630109 j) ((S.w558126 j).support.compl) (S.w744473 j) w441061
      have h2 : CategoryTheory.IsIso
          (AlgebraicGeometry.Scheme.Hom.stalkMap (S.w630109 j) a) :=
        w895636
          (Scheme.Opens.ι (S.w440371 (j + 1) ⁻¹ᵁ
            (S.w034668 j ⁻¹ᵁ (S.w558126 j).support.compl))) (S.w630109 j)
          ⟨a, w278159⟩ (w358465 _ _) (w358465 _ _)
      have hb : (S.w440371 j).base ((S.w630109 j).base a)
          = (S.w034668 j).base ((S.w440371 (j + 1)).base a) := by
        have h := congrArg (fun f : S.w917469 (j + 1) ⟶ S.v538031 j => f.base a)
          (S.w744473 j)
        simpa using h
      have w364684 : S.w386473.v462320 j ((S.w440371 j).base ((S.w630109 j).base a)) := by
        rw [hb]
        exact w005232
      have w680186 := ih (Nat.le_of_succ_le hj) ((S.w630109 j).base a) w364684
      rw [w322038.w018200, AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
      exact w918143 _ _ w680186 h2

private theorem w105577 {A B : CommRingCat.{u}} (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ] : (CommRingCat.Hom.hom ψ).FormallySmooth := by
  have hb : Function.Bijective (CommRingCat.Hom.hom ψ) :=
    CategoryTheory.ConcreteCategory.bijective_of_isIso ψ
  exact RingHom.FormallySmooth.of_bijective hb

private theorem w979004 {R A B : CommRingCat.{u}} (φ : R ⟶ A) (ψ : A ⟶ B)
    [CategoryTheory.IsIso ψ]
    (h : (CommRingCat.Hom.hom (φ ≫ ψ)).FormallySmooth) :
    (CommRingCat.Hom.hom φ).FormallySmooth := by
  have h1 : (φ ≫ ψ) ≫ CategoryTheory.inv ψ = φ := by
    rw [CategoryTheory.Category.assoc, CategoryTheory.IsIso.hom_inv_id,
      CategoryTheory.Category.comp_id]
  rw [← h1, CommRingCat.hom_comp]
  exact RingHom.FormallySmooth.comp h (w105577 (CategoryTheory.inv ψ))

theorem w893218 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hopen : ∀ j < S.v725453, IsOpen (S.w584232 j))
    (hsmooth : S.w291389)
    (i : ℕ) (hi : i < S.v725453) (q : ↥(S.w461403 i))
    (hq : S.w386473.v462320 i ((S.w440371 i).base ((S.w715223 i).base q))) :
    (S.w463566 i).base q ∉
      ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro hmem
  have w418967 : AlgebraicGeometry.IsReduced (S.w917469 i) :=
    S.w602566 hN i (le_of_lt hi)
  have hnl : TopologicalSpace.NoetherianSpace ↥(S.v538031 i) := by
    have := hN i (le_of_lt hi)
    infer_instance
  have hna : TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
    S.w053011 i
  obtain ⟨e, he⟩ := S.w601520 i hna (hopen i hi)
  have hfi : AlgebraicGeometry.IsOpenImmersion (S.w715223 i) := by
    rw [← he]
    infer_instance
  have hab : AlgebraicGeometry.IsOpenImmersion S.w362128 :=
    w947660.w276886 S
  have hchain := w017081 S hN i (le_of_lt hi) ((S.w715223 i).base q) hq
  have w387345 : AlgebraicGeometry.Smooth (S.w463566 i ≫ w864074) := by
    rw [w345175 S i]
    exact hsmooth i hi
  have w127334 : CategoryTheory.IsIso
      (AlgebraicGeometry.Scheme.Hom.stalkMap (S.w463566 i) q) := by
    have h1 : CategoryTheory.IsIso (AlgebraicGeometry.Scheme.Hom.stalkMap S.w362128
        ((S.w346166 i).base ((S.w715223 i).base q))) := w358465 _ _
    have h2 : CategoryTheory.IsIso
        (AlgebraicGeometry.Scheme.Hom.stalkMap (S.w715223 i) q) :=
      w358465 _ _
    rw [w322038.w958157, AlgebraicGeometry.Scheme.Hom.stalkMap_comp,
      AlgebraicGeometry.Scheme.Hom.stalkMap_comp]
    exact w918143 _ _ (w918143 _ _ h1 hchain) h2
  have htop : (S.w463566 i ≫ w864074).smoothLocus = ⊤ :=
    AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff.mpr w387345
  have w456579 : q ∈ (S.w463566 i ≫ w864074).smoothLocus := by
    rw [htop]
    exact TopologicalSpace.Opens.mem_top q
  have w596599 := AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mp w456579
  rw [AlgebraicGeometry.Scheme.Hom.stalkMap_comp] at w596599
  have w020984 : (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap w864074
      ((S.w463566 i).base q))).FormallySmooth :=
    w979004 _ _ w596599
  have w660186 : (S.w463566 i).base q ∈ w864074.smoothLocus :=
    AlgebraicGeometry.Scheme.Hom.mem_smoothLocus.mpr w020984
  exact hmem w660186

theorem w388198 [AlgebraicGeometry.IsReduced Y]
    (hN : ∀ j ≤ S.v725453, AlgebraicGeometry.IsNoetherian (S.v538031 j))
    (hopen : ∀ j < S.v725453, IsOpen (S.w584232 j))
    (hsmooth : S.w291389)
    (i : ℕ) (hi : i < S.v725453) (q : ↥(S.w461403 i))
    (hq : ∀ E ∈ S.v064836 i,
      (S.w440371 i).base ((S.w715223 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds ↥(S.v538031 i)) : Set ↥(S.v538031 i))) :
    (S.w463566 i).base q ∉
      ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  have w798851 : S.w386473.v462320 i ((S.w440371 i).base ((S.w715223 i).base q)) :=
    w275861 S hN i (le_of_lt hi)
      ((S.w440371 i).base ((S.w715223 i).base q)) hq
  exact w893218 S hN hopen hsmooth i hi q w798851

end w322038

private theorem w521286 {k : Type u} [Field k] [CharZero k]
    {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w322038 k Y w864074) :
    ∀ (i : ℕ), i ≤ S.w047417.length →
      ∀ E : (S.w047417.v482225 i).IdealSheafData, E ∈ S.w047417.boundary i →
        ∀ x : ↥(S.w047417.v482225 i), x ∈ (E.support : Set ↥(S.w047417.v482225 i)) →
          ¬ S.w386473.v462320 i x := by
  intro i
  induction i with
  | zero =>
      intro _ E hE x _ _
      rw [S.w047417.boundary_zero] at hE
      simp at hE
  | succ i ih =>
      intro hi E hE x hx w005232
      have hilt : i < S.w047417.length := hi
      rw [S.w047417.w728793 i hilt, List.mem_append] at hE
      have w754823 := (S.w386473.w937407 i x).mp w005232
      rcases hE with hE | hE
      · obtain ⟨E', w745764, rfl⟩ := List.mem_map.mp hE
        have hmem : x ∈ ((E'.comap (S.w047417.w058096 i)).support :
            Set ↥(S.w047417.v482225 (i + 1))) :=
          AlgebraicGeometry.Scheme.IdealSheafData.support_antitone
            (w947660.w828430 (S.w047417.w058096 i)
              (S.w047417.center i) E') hx
        have w145499 : (S.w047417.w058096 i).base x ∈
            (E'.support : Set ↥(S.w047417.v482225 i)) :=
          w315883.w334762 (S.w047417.w058096 i) E' x hmem
        exact ih (Nat.le_of_succ_le hi) E' w745764 _ w145499 w754823.2
      · rw [List.mem_singleton] at hE
        subst hE
        rw [S.w047417.w354559 i] at hx
        have w145499 : (S.w047417.w058096 i).base x ∈
            ((S.w047417.center i).support : Set ↥(S.w047417.v482225 i)) :=
          w315883.w334762 (S.w047417.w058096 i)
            (S.w047417.center i) x hx
        exact w754823.1 w145499

theorem w448460 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074]
    (i : ℕ) (hi : i ≤ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453)
    (E : ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i).IdealSheafData)
    (hE : E ∈ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v064836 i)
    (x : ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i))
    (hx : x ∈ ((E.support : TopologicalSpace.Closeds
        ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) :
      Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i))) :
    ¬ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w386473.v462320 i x :=
  w521286 (w322038.w657387 A w246726 w937731 w387345 k Y w864074) i hi E hE
    x hx

theorem w858025 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (hopen : ∀ j < (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453,
      IsOpen ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w584232 j))
    (w951016 : (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w188871)
    (i : ℕ) (hi : i < (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453) :
    ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i ≫
          (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base ⁻¹'
        (⋃ E ∈ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v064836 i,
          ((E.support : TopologicalSpace.Closeds
              ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) :
            Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i))) ⊆
      ⇑((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w463566 i).base ⁻¹'
        ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := by
  intro q hq
  have hq' : ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i ≫
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base q ∈
      ⋃ E ∈ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v064836 i,
        ((E.support : TopologicalSpace.Closeds
            ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) :
          Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) := hq
  obtain ⟨E, hE, hmem⟩ := Set.mem_iUnion₂.mp hq'
  have hbase : ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i ≫
        (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base q
      = ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base
          (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base q) :=
    w735613 _ _ q
  rw [hbase] at hmem
  have hnc := w448460 A w246726 w937731 w387345 k Y w864074 i (le_of_lt hi) E hE
    (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base
      (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base q)) hmem
  have w523213 := (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w846139
    (w871718 A w246726 w937731 w387345 k Y w864074) hopen w951016 i (le_of_lt hi)
    (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base q) hnc
  show ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w463566 i).base q ∈
    ((w541461 w864074 : TopologicalSpace.Closeds ↥Y) : Set ↥Y)
  rw [w322038.w958157, w735613]
  exact w523213

theorem w888828 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u}) (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    (w864074 : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    (hopen : ∀ j < (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v725453,
      IsOpen ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w584232 j))
    (hsmooth : (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w291389)
    (w951016 : (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w188871) :
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074).w008436 := by
  intro i hi
  refine Set.Subset.antisymm ?_
    (w858025 A w246726 w937731 w387345 k Y w864074 hopen w951016 i hi)
  intro q hq
  by_contra hcon
  have w785378 : ∀ E ∈ (w322038.w657387 A w246726 w937731 w387345 k Y w864074).v064836 i,
      ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i).base
          (((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i).base q) ∉
        ((E.support : TopologicalSpace.Closeds
            ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) :
          Set ↥((w322038.w657387 A w246726 w937731 w387345 k Y w864074).v538031 i)) := by
    intro E hE hmem
    refine hcon ?_
    have hb := w735613
      ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w715223 i)
      ((w322038.w657387 A w246726 w937731 w387345 k Y w864074).w440371 i) q
    simp only [Set.mem_preimage, hb]
    exact Set.mem_iUnion₂.mpr ⟨E, hE, hmem⟩
  exact (w322038.w657387 A w246726 w937731 w387345 k Y
      w864074).w388198
    (w871718 A w246726 w937731 w387345 k Y w864074) hopen hsmooth i hi q w785378 hq

theorem w651047 (A : w940945.{u})
    (w246726 : w975425.{u}) (w937731 : w544082.{u})
    (w387345 : w650846.{u})
    (hiso : w478839 A w246726 w937731 w387345)
    (hsmooth : w468459 A w246726 w937731 w387345)
    (w663913 : w650310 A w246726 w937731 w387345)
    (w951016 : w111725 A w246726 w937731 w387345 w663913) :
    w276015 A w246726 w937731 w387345 := by
  intro k _ _ Y w864074 _ _ _ _
  refine w888828 A w246726 w937731 w387345 k Y w864074 (hiso k Y w864074)
    (hsmooth k Y w864074) ?_
  exact w322038.w089607
    (w322038.w657387 A w246726 w937731 w387345 k Y w864074) (w663913 k Y w864074) (w951016 k Y w864074)

end w947660

end
