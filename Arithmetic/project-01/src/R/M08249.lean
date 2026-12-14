import Mathlib
import R.M94334
import R.M25534
import R.M61719
import R.M18867
import R.M86477
import R.M12063
import R.M46149
import R.M73430
import R.M18840
import R.M80447
import R.M20159
import R.M31313

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

namespace w405433

variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {w864074 : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType w864074]
  {S S' : w534533 k Y w864074}

private theorem w611446 {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (f : α → β) (g : β → α) (hf : Continuous f) (hg : Continuous g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) (C : Set α) :
    C ∈ irreducibleComponents α ↔ f '' C ∈ irreducibleComponents β := by
  have hinj : Function.Injective f := by
    intro a b hab
    have h := congrArg g hab
    rwa [hgf, hgf] at h
  have w091355 : ∀ s : Set α, IsIrreducible s → IsIrreducible (f '' s) := fun s hs =>
    hs.image f hf.continuousOn
  have w140770 : ∀ t : Set β, IsIrreducible t → IsIrreducible (g '' t) := fun t ht =>
    ht.image g hg.continuousOn
  have w102701 : g '' (f '' C) = C := by
    apply Set.Subset.antisymm
    · rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      rwa [hgf]
    · intro x hx
      exact ⟨f x, ⟨x, hx, rfl⟩, hgf x⟩
  constructor
  · intro w819175
    have hC : IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C := w819175
    show IsIrreducible (f '' C) ∧ ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C
    refine ⟨w091355 C hC.1, ?_⟩
    intro t ht hsub
    have w117265 : f '' C ⊆ t := hsub
    have w039145 : C ⊆ g '' t := fun x hx => ⟨f x, w117265 ⟨x, hx, rfl⟩, hgf x⟩
    have hle : g '' t ⊆ C := hC.2 (w140770 t ht) w039145
    intro y hy
    exact ⟨g y, hle ⟨y, hy, rfl⟩, hfg y⟩
  · intro w819175
    have hC : IsIrreducible (f '' C) ∧
        ∀ ⦃b : Set β⦄, IsIrreducible b → f '' C ≤ b → b ≤ f '' C := w819175
    show IsIrreducible C ∧ ∀ ⦃b : Set α⦄, IsIrreducible b → C ≤ b → b ≤ C
    refine ⟨?_, ?_⟩
    · have h1 := w140770 _ hC.1
      rwa [w102701] at h1
    · intro t ht hsub
      have w117265 : C ⊆ t := hsub
      have w962343 : f '' C ⊆ f '' t := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, w117265 hx, rfl⟩
      have hle : f '' t ⊆ f '' C := hC.2 (w091355 t ht) w962343
      intro x hx
      obtain ⟨x', hx', hxx⟩ := hle ⟨x, hx, rfl⟩
      have w734974 : x' = x := hinj hxx
      rwa [← w734974]

theorem w875537 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453)
    (C : Set ↥(S.w917469 i)) :
    C ∈ S.w480388 i ↔
      ⇑((P.w816540 i hi.le).hom) '' C ∈ S'.w480388 i := by
  have hgf : ∀ x : ↥(S.w917469 i),
      ((P.w816540 i hi.le).inv).base (((P.w816540 i hi.le).hom).base x) = x := fun x =>
    Scheme.hom_inv_apply (P.w816540 i hi.le) x
  have hfg : ∀ y : ↥(S'.w917469 i),
      ((P.w816540 i hi.le).hom).base (((P.w816540 i hi.le).inv).base y) = y := fun y =>
    Scheme.inv_hom_apply (P.w816540 i hi.le) y
  have hcomm : ∀ x : ↥(S.w917469 i),
      (S'.w440371 i).base (((P.w816540 i hi.le).hom).base x)
        = (P.w679184 i hi.le).base ((S.w440371 i).base x) := fun x =>
    congrArg (fun g : S.w917469 i ⟶ S'.v538031 i => g.base x)
      (P.w550333 i hi.le)
  have hinj :=
    (AlgebraicGeometry.Scheme.Hom.isClosedEmbedding (P.w679184 i hi.le)).injective
  have hsupp := P.w912116 i hi
  simp only [w534533.w920117]
  refine and_congr (w611446 (⇑((P.w816540 i hi.le).hom))
    (⇑((P.w816540 i hi.le).inv)) (P.w816540 i hi.le).hom.base.hom.continuous
    (P.w816540 i hi.le).inv.base.hom.continuous hgf hfg C) ?_
  constructor
  · intro h z hz
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨x, hxC, rfl⟩ := hy
    rw [hsupp]
    exact ⟨(S.w440371 i).base x, h ⟨x, hxC, rfl⟩, (hcomm x).symm⟩
  · intro h z hz
    obtain ⟨x, hxC, rfl⟩ := hz
    have hmem : (S'.w440371 i).base (((P.w816540 i hi.le).hom).base x)
        ∈ ((S'.w558126 i).support : Set ↥(S'.v538031 i)) :=
      h ⟨((P.w816540 i hi.le).hom).base x, ⟨x, hxC, rfl⟩, rfl⟩
    rw [hsupp] at hmem
    obtain ⟨w, hw, w933906⟩ := hmem
    have w155581 : (P.w679184 i hi.le).base w
        = (P.w679184 i hi.le).base ((S.w440371 i).base x) := w933906.trans (hcomm x)
    have hwx : w = (S.w440371 i).base x := hinj w155581
    rwa [hwx] at hw

private theorem w356164 {α β : Type u} (f : α → β)
    (hf : Function.Surjective f) (A : Set (Set α)) (B : Set (Set β))
    (h : ∀ C : Set α, C ∈ A ↔ f '' C ∈ B) :
    ⋃₀ B = f '' (⋃₀ A) := by
  apply Set.Subset.antisymm
  · rintro x ⟨D, hD, hxD⟩
    obtain ⟨y, rfl⟩ := hf x
    refine ⟨y, ⟨f ⁻¹' D, ?_, hxD⟩, rfl⟩
    refine (h (f ⁻¹' D)).mpr ?_
    rw [Set.image_preimage_eq D hf]
    exact hD
  · rintro z ⟨y, hy, rfl⟩
    obtain ⟨C, hC, w567796⟩ := hy
    exact ⟨f '' C, (h C).mp hC, ⟨y, w567796, rfl⟩⟩

theorem w682795 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    S'.w584232 i = ⇑((P.w816540 i hi.le).hom) '' S.w584232 i := by
  have hsurj : Function.Surjective ⇑((P.w816540 i hi.le).hom) :=
    (Scheme.homeoOfIso (P.w816540 i hi.le)).surjective
  rw [S'.w938959 i, S.w938959 i]
  exact w356164 _ hsurj _ _
    (fun C => P.w875537 i hi C)

private theorem w149974 {X Z : Scheme.{u}} (e : X ≅ Z) (A : Set ↥X) :
    ⇑(e.hom) '' A = ⇑(e.inv) ⁻¹' A := by
  apply Set.Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    have h : ⇑(e.inv) (⇑(e.hom) x) = x := Scheme.hom_inv_apply e x
    simpa only [Set.mem_preimage, h] using hx
  · intro z hz
    exact ⟨⇑(e.inv) z, hz, Scheme.inv_hom_apply e z⟩

theorem w677563 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    S'.w584232 i = ⇑((P.w816540 i hi.le).inv) ⁻¹' S.w584232 i :=
  (P.w682795 i hi).trans
    (w149974 (P.w816540 i hi.le) (S.w584232 i))

theorem w591588 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    ⇑((P.w816540 i hi.le).hom) ⁻¹' S'.w584232 i = S.w584232 i := by
  rw [P.w682795 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.w816540 i hi.le)).injective

theorem w448719 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) =
      ⇑((P.w816540 i hi.le).hom) '' (↑(S.w355446 i) : Set ↥(S.w917469 i)) := by
  have h1 : (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) = closure (S'.w584232 i) := rfl
  have h2 : (↑(S.w355446 i) : Set ↥(S.w917469 i)) = closure (S.w584232 i) := rfl
  rw [h1, h2, P.w682795 i hi]
  exact ((Scheme.homeoOfIso (P.w816540 i hi.le)).image_closure (S.w584232 i)).symm

theorem w570333 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    ⇑((P.w816540 i hi.le).hom) ⁻¹' (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) =
      (↑(S.w355446 i) : Set ↥(S.w917469 i)) := by
  rw [P.w448719 i hi]
  exact Set.preimage_image_eq _ (Scheme.homeoOfIso (P.w816540 i hi.le)).injective

theorem w073219 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.v725453) :
    (S'.w656670 i).comap (P.w816540 i hi.le).hom = S.w656670 i := by
  have hn' : TopologicalSpace.NoetherianSpace ↥(S'.w917469 i) :=
    S'.w845133 i hi.le
  have hn : TopologicalSpace.NoetherianSpace ↥(S.w917469 i) :=
    S.w845133 i (P.w103073 hi.le)
  have hr' : AlgebraicGeometry.IsReduced (S'.w917469 i) :=
    S'.w291081 i hi.le
  have hr : AlgebraicGeometry.IsReduced (S.w917469 i) :=
    S.w291081 i (P.w103073 hi.le)
  have hfl : AlgebraicGeometry.Flat (P.w816540 i hi.le).hom := inferInstance
  have hS : S'.w480388 i ⊆ irreducibleComponents ↥(S'.w917469 i) :=
    fun C hC => ((S'.w920117 i C).mp hC).1
  have w512847 : (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) = ⋃₀ (S'.w480388 i) :=
    (S'.w175597 i).trans (S'.w938959 i)
  have hZ' : (↑(S.w355446 i) : Set ↥(S.w917469 i)) =
      ⇑((P.w816540 i hi.le).hom).base ⁻¹' (⋃₀ (S'.w480388 i)) := by
    rw [← w512847]
    exact (P.w570333 i hi).symm
  rw [S'.w814144 i, S.w814144 i]
  exact w984104 (P.w816540 i hi.le).hom hS w512847 hZ'

private theorem w248641 {X Z : Scheme.{u}} (e : X ≅ Z)
    (I : X.IdealSheafData) (J : Z.IdealSheafData) (h : J.comap e.hom = I) :
    ∃ u : I.subscheme ≅ J.subscheme, u.hom ≫ J.subschemeι = I.subschemeι ≫ e.hom := by
  have h1 : J ≤ I.map e.hom :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq h)
  have hcomp : I.comap e.inv = J := by
    rw [← h, ← Scheme.IdealSheafData.comap_comp, e.inv_hom_id,
      Scheme.IdealSheafData.comap_id]
  have h2 : I ≤ J.map e.inv :=
    Scheme.IdealSheafData.le_map_iff_comap_le.mpr (le_of_eq hcomp)
  obtain ⟨a, ha⟩ : ∃ a : I.subscheme ⟶ J.subscheme,
      a ≫ J.subschemeι = I.subschemeι ≫ e.hom :=
    ⟨I.subschemeMap J e.hom h1, Scheme.IdealSheafData.subschemeMap_subschemeι I J e.hom h1⟩
  obtain ⟨b, hb⟩ : ∃ b : J.subscheme ⟶ I.subscheme,
      b ≫ I.subschemeι = J.subschemeι ≫ e.inv :=
    ⟨J.subschemeMap I e.inv h2, Scheme.IdealSheafData.subschemeMap_subschemeι J I e.inv h2⟩
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · refine (cancel_mono I.subschemeι).mp ?_
    rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, e.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · refine (cancel_mono J.subschemeι).mp ?_
    rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, e.inv_hom_id,
      Category.comp_id, Category.id_comp]

theorem w707771 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.v725453) :
    ∃ e : S.w461403 i ≅ S'.w461403 i,
      e.hom ≫ S'.w715223 i = S.w715223 i ≫ (P.w816540 i hi.le).hom := by
  exact w248641 (P.w816540 i hi.le) (S.w656670 i)
    (S'.w656670 i) (P.w073219 i hi)

def w667589 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.v725453) : S.w461403 i ≅ S'.w461403 i :=
  (P.w707771 i hi).choose

@[reassoc]
theorem w882024 (P : w405433 S S') [AlgebraicGeometry.IsReduced Y] (i : ℕ)
    (hi : i < S'.v725453) :
    (P.w667589 i hi).hom ≫ S'.w715223 i = S.w715223 i ≫ (P.w816540 i hi.le).hom :=
  (P.w707771 i hi).choose_spec

theorem w019621 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (P.w816540 i hi.le).hom ⁻¹ᵁ (S'.w893339 i) = S.w893339 i := by
  have h : ⇑((P.w816540 i hi.le).hom) ⁻¹' (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) =
      (↑(S.w355446 i) : Set ↥(S.w917469 i)) := P.w570333 i hi
  have h2 : ⇑((P.w816540 i hi.le).hom) ⁻¹'
      ((↑(S'.w355446 i) : Set ↥(S'.w917469 i))ᶜ) =
      ((↑(S.w355446 i) : Set ↥(S.w917469 i))ᶜ) := by
    rw [Set.preimage_compl, h]
  exact TopologicalSpace.Opens.ext h2

theorem w216681 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (↑(S'.w893339 i) : Set ↥(S'.w917469 i)) =
      ⇑((P.w816540 i hi.le).hom) '' (↑(S.w893339 i) : Set ↥(S.w917469 i)) := by
  have key : (↑(S'.w355446 i) : Set ↥(S'.w917469 i)) =
      ⇑((P.w816540 i hi.le).inv) ⁻¹' (↑(S.w355446 i) : Set ↥(S.w917469 i)) :=
    (P.w448719 i hi).trans
      (w149974 (P.w816540 i hi.le)
        (↑(S.w355446 i) : Set ↥(S.w917469 i)))
  rw [S'.w591710 i, S.w591710 i, key,
    w149974 (P.w816540 i hi.le)
      ((↑(S.w355446 i) : Set ↥(S.w917469 i))ᶜ),
    Set.preimage_compl]

theorem w429312 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (S'.w277288 i).comap (P.w816540 i hi.le).hom = S.w277288 i := by
  have w428092 : S'.w558126 i = (S.w558126 i).map (P.w679184 i hi.le) := by
    rw [P.w366638 i hi, w244024]
  simp only [w534533.w994380]
  rw [← Scheme.IdealSheafData.comap_comp, P.w550333 i hi.le,
    Scheme.IdealSheafData.comap_comp, w428092, w711317]

private theorem w367099 {X Z : Scheme.{u}} (e : X ≅ Z) (U : X.Opens)
    (U' : Z.Opens) (hU : e.hom ⁻¹ᵁ U' = U) :
    ∃ ψ : U.toScheme ⟶ U'.toScheme, IsIso ψ ∧ ψ ≫ U'.ι = U.ι ≫ e.hom := by
  have w319936 : ∀ y : ↥X, y ∈ (U : Set ↥X) → ⇑e.hom.base y ∈ (U' : Set ↥Z) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := by rw [hU]; exact hy
    exact h
  have w184867 : ∀ y : ↥X, ⇑e.hom.base y ∈ (U' : Set ↥Z) → y ∈ (U : Set ↥X) := by
    intro y hy
    have h : y ∈ (↑(e.hom ⁻¹ᵁ U') : Set ↥X) := hy
    rwa [hU] at h
  have h1 : Set.range ⇑(U.ι ≫ e.hom).base ⊆ Set.range ⇑U'.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    show ⇑e.hom.base (⇑U.ι.base x) ∈ (U' : Set ↥Z)
    exact w319936 _ x.2
  have h2 : Set.range ⇑(U'.ι ≫ e.inv).base ⊆ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y, rfl⟩
    show ⇑e.inv.base (⇑U'.ι.base y) ∈ (U : Set ↥X)
    refine w184867 _ ?_
    have hy : ⇑e.hom.base (⇑e.inv.base (⇑U'.ι.base y)) = ⇑U'.ι.base y :=
      Scheme.inv_hom_apply e (⇑U'.ι.base y)
    rw [hy]
    exact y.2
  refine ⟨IsOpenImmersion.lift U'.ι (U.ι ≫ e.hom) h1, ?_, ?_⟩
  · refine ⟨⟨IsOpenImmersion.lift U.ι (U'.ι ≫ e.inv) h2, ?_, ?_⟩⟩
    · rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.hom_inv_id, Category.comp_id,
        Category.id_comp]
    · rw [← cancel_mono U'.ι, Category.assoc, IsOpenImmersion.lift_fac, ← Category.assoc,
        IsOpenImmersion.lift_fac, Category.assoc, e.inv_hom_id, Category.comp_id,
        Category.id_comp]
  · rw [IsOpenImmersion.lift_fac]

theorem w533730 (P : w405433 S S') (i : ℕ) (hi : i < S'.v725453) :
    (S'.w531818 i).comap (P.w816540 i hi.le).hom = S.w531818 i := by
  have w862942 : TopologicalSpace.NoetherianSpace ↥(S'.w917469 i) :=
    S'.w845133 i hi.le
  have w446949 : TopologicalSpace.NoetherianSpace ↥((S'.w893339 i).toScheme) :=
    w883052 (S'.w917469 i) (S'.w893339 i)
  have hqc : AlgebraicGeometry.QuasiCompact (S'.w893339 i).ι :=
    ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  have hfl : AlgebraicGeometry.Flat (P.w816540 i hi.le).hom := inferInstance
  obtain ⟨ψ, hψ, w363611⟩ := w367099 (P.w816540 i hi.le) (S.w893339 i)
    (S'.w893339 i) (P.w019621 i hi)
  have := hψ
  have H : IsPullback ψ (S.w893339 i).ι (S'.w893339 i).ι (P.w816540 i hi.le).hom :=
    IsPullback.of_horiz_isIso ⟨w363611⟩
  have key := w917291 H
    ((S'.w277288 i).comap (S'.w893339 i).ι)
  have hW : ((S'.w277288 i).comap (S'.w893339 i).ι).comap ψ
      = (S.w277288 i).comap (S.w893339 i).ι := by
    rw [← Scheme.IdealSheafData.comap_comp, w363611, Scheme.IdealSheafData.comap_comp,
      P.w429312 i hi]
  rw [hW] at key
  have hS' : S'.w531818 i
      = ((S'.w277288 i).comap (S'.w893339 i).ι).map (S'.w893339 i).ι :=
    (S'.w007188 i).trans (w348160 _ _).symm
  have hS : S.w531818 i
      = ((S.w277288 i).comap (S.w893339 i).ι).map (S.w893339 i).ι :=
    (S.w007188 i).trans (w348160 _ _).symm
  rw [hS', hS]
  exact key

end w405433

end w947660

end
