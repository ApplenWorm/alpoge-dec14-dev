import Mathlib
import R.M25534
import R.M86799
import R.M86160
import R.M73645
import R.M97060
import R.M97966
import R.M90830
import R.M29553

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

private theorem w648180 {α : Type u} [TopologicalSpace α] {s : Set α}
    {T : Set s} (h : IsPreirreducible (Subtype.val '' T)) : IsPreirreducible T := by
  intro u v hu w573381 w000959 w933533
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.mp hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.mp w573381
  obtain ⟨a, w404379, hau⟩ := w000959
  obtain ⟨b, w108647, hbv⟩ := w933533
  obtain ⟨w, ⟨t, htT, rfl⟩, hwu, hwv⟩ :=
    h u' v' hu' hv' ⟨(a : α), ⟨a, w404379, rfl⟩, hau⟩ ⟨(b : α), ⟨b, w108647, rfl⟩, hbv⟩
  exact ⟨t, htT, hwu, hwv⟩

private theorem w166476 {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    (P : PrimeSpectrum Γ(X, V)) :
    ∃ hz : hV.fromSpec.base P ∈ V, hV.primeIdealOf ⟨hV.fromSpec.base P, hz⟩ = P := by
  have hz : hV.fromSpec.base P ∈ V := by
    have h : hV.fromSpec.base P ∈ Set.range hV.fromSpec.base := ⟨P, rfl⟩
    rwa [hV.range_fromSpec] at h
  refine ⟨hz, hV.fromSpec.isOpenEmbedding.injective ?_⟩
  rw [hV.fromSpec_primeIdealOf]

private theorem w478639 {X : Scheme.{u}} (I : X.IdealSheafData)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) :
    x ∈ I.support ↔ I.ideal ⟨V, hV⟩ ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  let _ : Algebra ↑Γ(X, V) ↑(X.presheaf.stalk x) :=
    RingHom.toAlgebra (X.presheaf.germ V x hx).hom
  have : IsLocalization.AtPrime ↑(X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hV.isLocalization_stalk ⟨x, hx⟩
  have hcomap : Ideal.comap (X.presheaf.germ V x hx).hom
      (IsLocalRing.maximalIdeal ↑(X.presheaf.stalk x))
      = (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
    have h := IsLocalization.AtPrime.under_maximalIdeal (R := ↑Γ(X, V))
      (S := ↑(X.presheaf.stalk x)) (I := (hV.primeIdealOf ⟨x, hx⟩).asIdeal)
    exact h
  rw [w049242, w259104 I x ⟨V, hV⟩ hx,
    Ideal.map_le_iff_le_comap]
  exact iff_of_eq (congrArg (fun J => I.ideal ⟨V, hV⟩ ≤ J) hcomap)

private theorem w392101 {X : Scheme.{u}} (Z : Closeds ↥X)
    {V : X.Opens} (hV : IsAffineOpen V) {x : ↥X} (hx : x ∈ V) (w859824 : x ∈ (Z : Set ↥X)) :
    (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      ≤ (hV.primeIdealOf ⟨x, hx⟩).asIdeal := by
  have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal ⟨V, hV⟩
      = PrimeSpectrum.vanishingIdeal (hV.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
  intro f hf
  rw [heq, PrimeSpectrum.mem_vanishingIdeal] at hf
  refine hf (hV.primeIdealOf ⟨x, hx⟩) ?_
  have : hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) = x := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  show hV.fromSpec.base (hV.primeIdealOf ⟨x, hx⟩) ∈ (Z : Set ↥X)
  rw [this]
  exact w859824

private theorem w657396 {X : Scheme.{u}} (I : X.IdealSheafData)
    (Z : Closeds ↥X) (h : (Z : Set ↥X) ⊆ (I.support : Set ↥X)) :
    I ≤ Scheme.IdealSheafData.vanishingIdeal Z := by
  have key : ∀ U : X.affineOpens,
      I.ideal U ≤ (Scheme.IdealSheafData.vanishingIdeal Z).ideal U := by
    intro U f hf
    have heq : (Scheme.IdealSheafData.vanishingIdeal Z).ideal U
        = PrimeSpectrum.vanishingIdeal (U.2.fromSpec.base ⁻¹' (Z : Set ↥X)) := rfl
    rw [heq, PrimeSpectrum.mem_vanishingIdeal]
    intro P hP
    obtain ⟨hz, w138866⟩ := w166476 U.2 P
    have hzs : U.2.fromSpec.base P ∈ I.support := h hP
    rw [w478639 I U.2 hz, w138866] at hzs
    exact hzs hf
  exact key

structure w504665 {X : Scheme.{u}} (D : X.IdealSheafData) (C : Set X) : Prop where
  isIrreducible : IsIrreducible C
  maximal : ∀ C' : Set X, IsIrreducible C' → C ⊆ C' → C' ⊆ (D.support : Set X) → C' = C
  w291311 : C ⊆ (D.support : Set X)

namespace w504665

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem v468056 (hC : w504665 D C) : IsClosed C :=
  w269849 D hC.isIrreducible hC.w291311 hC.maximal

theorem v742615 (hC : w504665 D C) :
    closure {hC.isIrreducible.genericPoint} = C :=
  hC.isIrreducible.isGenericPoint_genericPoint hC.v468056

theorem w972705 (hC : w504665 D C) :
    hC.isIrreducible.genericPoint ∈ C := by
  have h : hC.isIrreducible.genericPoint ∈ closure {hC.isIrreducible.genericPoint} :=
    subset_closure (Set.mem_singleton _)
  rwa [hC.v742615] at h

theorem v615700 (hC : w504665 D C) {x : X} (hx : x ∈ C) :
    hC.isIrreducible.genericPoint ⤳ x := by
  refine specializes_iff_mem_closure.mpr ?_
  rw [hC.v742615]
  exact hx

theorem w774287 (hC : w504665 D C) :
    hC.isIrreducible.genericPoint ∈ (D.support : Set X) :=
  hC.w291311 hC.w972705

end w504665

theorem w227329 {X : Scheme.{u}} (D : X.IdealSheafData) (x : X)
    (hx : x ∈ (D.support : Set X)) :
    ∃ C : Set X, w504665 D C ∧ x ∈ C := by
  have hchain : ∀ c ⊆ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)},
      IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)}, ∀ s ∈ c, s ⊆ ub := by
    intro c w234599 hch w713276
    refine ⟨⋃₀ c, ⟨⟨?_, ?_⟩, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨t, ht⟩ := w713276
      obtain ⟨y, hy⟩ := (w234599 ht).1.nonempty
      exact ⟨y, t, ht, hy⟩
    · rintro u v hu w573381 ⟨y, ⟨q, hq, w415551⟩, w003997⟩ ⟨z, ⟨r, hr, hzr⟩, w525928⟩
      rcases hch.total hq hr with h | h
      · obtain ⟨w, hw, w083299⟩ := (w234599 hr).1.2 u v hu w573381 ⟨y, h w415551, w003997⟩ ⟨z, hzr, w525928⟩
        exact ⟨w, ⟨r, hr, hw⟩, w083299⟩
      · obtain ⟨w, hw, w083299⟩ := (w234599 hq).1.2 u v hu w573381 ⟨y, w415551, w003997⟩ ⟨z, h hzr, w525928⟩
        exact ⟨w, ⟨q, hq, hw⟩, w083299⟩
    · exact Set.sUnion_subset fun t ht => (w234599 ht).2
  obtain ⟨m, hxm, hm⟩ := zorn_subset_nonempty
    {t : Set X | IsIrreducible t ∧ t ⊆ (D.support : Set X)} hchain {x}
    ⟨isIrreducible_singleton, Set.singleton_subset_iff.mpr hx⟩
  exact ⟨m, ⟨hm.1.1, fun C' hC' w475276 w444808 =>
    Set.Subset.antisymm (hm.2 ⟨hC', w444808⟩ w475276) w475276, hm.1.2⟩, hxm rfl⟩

theorem w263044 {X : Scheme.{u}} [TopologicalSpace.NoetherianSpace ↥X]
    (D : X.IdealSheafData) :
    {C : Set X | w504665 D C}.Finite := by
  have hfin : (irreducibleComponents ↥((D.support : Set X))).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  have w102701 : ∀ C ∈ {C : Set X | w504665 D C},
      (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) ∈
        irreducibleComponents ↥((D.support : Set X)) := by
    intro C hC
    have w535141 : C ⊆ (D.support : Set X) := hC.w291311
    have w316359 :
        (Subtype.val '' (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) : Set ↥X) = C :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact w535141)
    have hirr : IsIrreducible (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))) := by
      obtain ⟨y, hy⟩ := hC.isIrreducible.nonempty
      refine ⟨⟨⟨y, w535141 hy⟩, hy⟩, ?_⟩
      apply w648180
      rw [w316359]
      exact hC.isIrreducible.2
    refine ⟨hirr, ?_⟩
    intro T' hT' hle
    have h1 : IsIrreducible (Subtype.val '' T' : Set ↥X) :=
      hT'.image _ continuous_subtype_val.continuousOn
    have h2 : (Subtype.val '' T' : Set ↥X) ⊆ (D.support : Set X) := by
      rintro _ ⟨t, _, rfl⟩
      exact t.2
    have h3 : C ⊆ (Subtype.val '' T' : Set ↥X) := by
      rw [← w316359]
      exact Set.image_mono hle
    have h4 := hC.maximal _ h1 h3 h2
    intro t ht
    have hmem : (t : ↥X) ∈ C := by rw [← h4]; exact ⟨t, ht, rfl⟩
    exact hmem
  have hsub : (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X)))) ''
      {C : Set X | w504665 D C} ⊆ irreducibleComponents ↥((D.support : Set X)) := by
    rintro _ ⟨C, hC, rfl⟩
    exact w102701 C hC
  have hinj : Set.InjOn (fun C : Set X => (Subtype.val ⁻¹' C : Set ↥((D.support : Set X))))
      {C : Set X | w504665 D C} := by
    intro C1 h1 w171972 h2 heq
    have e1 :
        (Subtype.val '' (Subtype.val ⁻¹' C1 : Set ↥((D.support : Set X))) : Set ↥X) = C1 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h1.w291311)
    have e2 :
        (Subtype.val '' (Subtype.val ⁻¹' w171972 : Set ↥((D.support : Set X))) : Set ↥X) = w171972 :=
      Set.image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact h2.w291311)
    rw [← e1, ← e2]
    exact congrArg (Set.image Subtype.val) heq
  exact Set.Finite.of_finite_image (hfin.subset hsub) hinj

theorem w727187 {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : w378854 I) (x : X) : w787969 I x ≠ ⊥ := by
  intro hbot
  rw [w027300] at hI
  refine hI (irreducibleComponent x) (irreducibleComponent_mem_irreducibleComponents x) ?_
  have w081320 : IsIrreducible (irreducibleComponent x) := isIrreducible_irreducibleComponent
  have w344921 : IsClosed (irreducibleComponent x) := isClosed_irreducibleComponent
  have hgen : closure {w081320.genericPoint} = irreducibleComponent x :=
    w081320.isGenericPoint_genericPoint w344921
  have hspec : w081320.genericPoint ⤳ x := by
    rw [specializes_iff_mem_closure, hgen]
    exact mem_irreducibleComponent
  obtain ⟨V, hxV⟩ := Scheme.w441420 x
  have w243709 : w081320.genericPoint ∈ (V : X.Opens) := hspec.mem_open (V : X.Opens).isOpen hxV
  have w909957 : CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) w081320.genericPoint w243709)
      = (CommRingCat.Hom.hom (X.presheaf.stalkSpecializes hspec)).comp
        (CommRingCat.Hom.hom (X.presheaf.germ (V : X.Opens) x hxV)) := by
    rw [← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  have w271708 : w787969 I w081320.genericPoint = ⊥ := by
    rw [w259104 I w081320.genericPoint V w243709, w909957, ← Ideal.map_map,
      ← w259104 I x V hxV, hbot, Ideal.map_bot]
  have hbt : (⊥ : Ideal ↑(X.presheaf.stalk w081320.genericPoint)) ≠ ⊤ := by
    intro h
    have h1 : (1 : ↑(X.presheaf.stalk w081320.genericPoint)) ∈
        (⊥ : Ideal ↑(X.presheaf.stalk w081320.genericPoint)) := by
      rw [h]; exact Submodule.mem_top
    rw [Ideal.mem_bot] at h1
    exact one_ne_zero h1
  have hmem : w081320.genericPoint ∈ I.support :=
    (w784718 I _).mpr (by rw [w271708]; exact hbt)
  calc irreducibleComponent x = closure {w081320.genericPoint} := hgen.symm
    _ ⊆ closure ((I.support : Set ↥X)) :=
        closure_mono (Set.singleton_subset_iff.mpr hmem)
    _ = (I.support : Set ↥X) := I.support.isClosed.closure_eq

theorem w321850 {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : X.IdealSheafData) (hI : w378854 I) (x : X) : w900427 I x ≠ ⊤ :=
  w412157 I x (w727187 I hI x)

private theorem w886043 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} (D : X.IdealSheafData) {C : Set ↥X} (w746262 : IsClosed C)
    (w535141 : C ⊆ (D.support : Set ↥X))
    {W : X.Opens} (hW : IsAffineOpen W) {n : ℕ} (c : w624375 p W n) (S : Finset (Fin n))
    (hD : w360251 D W = c.w230504 S)
    (w506240 : ∀ y : ↥X, y ∈ W → y ∈ (D.support : Set ↥X) → y ∈ C) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨C, w746262⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
      = D.ideal ⟨W, hW⟩ := by
  refine le_antisymm ?_ ?_
  · have w062432 : (D.ideal ⟨W, hW⟩).IsRadical :=
      w536699 p hW c D S hD
    have w513829 : D.ideal ⟨W, hW⟩ = sInf {P : Ideal Γ(X, W) | D.ideal ⟨W, hW⟩ ≤ P ∧ P.IsPrime} := by
      rw [← Ideal.radical_eq_sInf, w062432.radical]
    rw [w513829]
    refine le_sInf ?_
    rintro P ⟨w704251, hPprime⟩
    obtain ⟨hz, w138866⟩ := w166476 hW ⟨P, hPprime⟩
    have hzs : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ D.support := by
      rw [w478639 D hW hz, w138866]
      exact w704251
    have hzC : hW.fromSpec.base (⟨P, hPprime⟩ : PrimeSpectrum Γ(X, W)) ∈ C := w506240 _ hz hzs
    have w471838 : (Scheme.IdealSheafData.vanishingIdeal (⟨C, w746262⟩ : Closeds ↥X)).ideal ⟨W, hW⟩
        ≤ (hW.primeIdealOf ⟨_, hz⟩).asIdeal :=
      w392101 (⟨C, w746262⟩ : Closeds ↥X) hW hz hzC
    rw [w138866] at w471838
    exact w471838
  · exact w657396 D (⟨C, w746262⟩ : Closeds ↥X) w535141 ⟨W, hW⟩

namespace w504665

variable {X : Scheme.{u}} {D : X.IdealSheafData} {C : Set X}

theorem w781598 [IsLocallyNoetherian X] (hC : w504665 D C)
    (I : X.IdealSheafData) (hI : w378854 I) :
    w900427 I hC.isIrreducible.genericPoint ≠ ⊤ :=
  w321850 I hI hC.isIrreducible.genericPoint

variable {k : Type u} [Field k]

theorem v026001 {C' : Set X} (hC : w504665 D C) (hC' : w504665 D C')
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j})
    (w713276 : C ≠ C') : Disjoint C C' := by
  rw [Set.disjoint_left]
  intro y w567796 w895668
  apply w713276
  obtain ⟨V, hV, hyV, w243709, n, c, j, hD, hspec, w882972, w159613⟩ :=
    w442212 p D hloc hC.isIrreducible hC.w291311 hC.maximal y w567796
  have w477194 : hC'.isIrreducible.genericPoint ⤳ y := hC'.v615700 w895668
  have w423837 : hC'.isIrreducible.genericPoint ∈ V := w477194.mem_open V.isOpen hyV
  have w729701 : hC'.isIrreducible.genericPoint ∈ D.support := hC'.w774287
  have w855199 : ∀ P : Ideal Γ(X, V), P.IsPrime → c.v724479 j ∈ P →
      P ≤ (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, w423837⟩).asIdeal →
      P = (hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, w423837⟩).asIdeal := by
    intro P hP w721131 hle
    obtain ⟨hz, w138866⟩ := w166476 hV ⟨P, hP⟩
    have hzs : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ D.support := by
      rw [w478639 D hV hz, w138866]
      rw [c.w301477 hV D {j} hD, Ideal.span_le]
      rintro f ⟨i, hi, rfl⟩
      have hij : i = j := by simpa using hi
      subst hij
      exact w721131
    have w217862 : (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, w423837⟩ := by
      rw [specializes_iff_mem_closure, PrimeSpectrum.closure_singleton,
        PrimeSpectrum.mem_zeroLocus]
      exact hle
    have w510052 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ⤳
        hC'.isIrreducible.genericPoint := by
      have w912313 := w217862.map hV.fromSpec.base.hom.continuous
      rwa [hV.fromSpec_primeIdealOf] at w912313
    have hclo : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} = C' := by
      refine hC'.maximal _ isIrreducible_singleton.closure ?_ ?_
      · have h1 : {hC'.isIrreducible.genericPoint} ⊆
            closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))} :=
          Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp w510052)
        have h2 := closure_mono h1
        rw [closure_closure] at h2
        rw [← hC'.v742615]
        exact h2
      · have h3 : closure {hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))}
            ⊆ closure ((D.support : Set ↥X)) :=
          closure_mono (Set.singleton_subset_iff.mpr hzs)
        rwa [D.support.isClosed.closure_eq] at h3
    have w745158 : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) ∈ C' := by
      rw [← hclo]; exact subset_closure (Set.mem_singleton _)
    have hzeq : hV.fromSpec.base (⟨P, hP⟩ : PrimeSpectrum Γ(X, V))
        = hC'.isIrreducible.genericPoint :=
      (w510052.antisymm (hC'.v615700 w745158)).eq
    have hfin : hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, w423837⟩
        = (⟨P, hP⟩ : PrimeSpectrum Γ(X, V)) := by
      rw [← w138866]
      congr 1
      exact Subtype.ext hzeq.symm
    exact (congrArg PrimeSpectrum.asIdeal hfin).symm
  have e1 := w624629 p hV c j D hD y
    hC.isIrreducible.genericPoint hyV w243709 hspec w882972 w159613
  have e2 := w624629 p hV c j D hD y
    hC'.isIrreducible.genericPoint hyV w423837 w477194 w729701 w855199
  have hP : hV.primeIdealOf ⟨hC.isIrreducible.genericPoint, w243709⟩
      = hV.primeIdealOf ⟨hC'.isIrreducible.genericPoint, w423837⟩ :=
    PrimeSpectrum.ext (e1.trans e2.symm)
  have w557215 : hC.isIrreducible.genericPoint = hC'.isIrreducible.genericPoint := by
    have h := congrArg (fun q => hV.fromSpec.base q) hP
    simpa only [hV.fromSpec_primeIdealOf] using h
  rw [← hC.v742615, ← hC'.v742615, w557215]

theorem w823427 [TopologicalSpace.NoetherianSpace ↥X] (hC : w504665 D C)
    (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j})
    (x : X) (hx : x ∈ C) :
    ∃ (V : X.Opens) (hV : IsAffineOpen V) (_ : x ∈ V) (n : ℕ) (c : w624375 p V n) (j : Fin n),
      w360251 D V = c.w230504 {j} ∧
      (∀ y : X, y ∈ V → y ∈ (D.support : Set X) → y ∈ C) ∧
      (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)).ideal ⟨V, hV⟩ = D.ideal ⟨V, hV⟩ ∧
      (∀ W : X.affineOpens, (↑W : X.Opens) ≤ V →
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)).ideal W = D.ideal W) ∧
      (∀ y : X, y ∈ V →
        w787969 (Scheme.IdealSheafData.vanishingIdeal
          (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)) y = w787969 D y) := by
  obtain ⟨U, hxU, n, c₀, hU⟩ := hloc x
  have hxs : x ∈ (D.support : Set X) := hC.w291311 hx
  have w914572 : ∃ j : Fin n, w360251 D U = c₀.w230504 {j} := by
    rcases hU with h | h
    · exact absurd hxs (w042609 D U h x hxU)
    · exact h
  obtain ⟨j, w641463⟩ := w914572
  obtain ⟨B, w986679, hxB, w236528⟩ :
      ∃ B : Set ↥X, IsClosed B ∧ x ∉ B ∧
        ∀ y : ↥X, y ∈ (D.support : Set X) → y ∉ B → y ∈ C := by
    refine ⟨⋃ C'' ∈ {C'' : Set X | w504665 D C''} \ {C}, C'', ?_, ?_, ?_⟩
    · refine Set.Finite.isClosed_biUnion
        ((w263044 D).subset Set.sdiff_subset) ?_
      intro C'' hC''
      exact hC''.1.v468056
    · intro hmem
      obtain ⟨C'', w118960, w468146⟩ := Set.mem_iUnion₂.mp hmem
      exact Set.disjoint_left.mp
        (hC.v026001 w118960.1 p hloc (fun h => w118960.2 h.symm)) hx w468146
    · intro y w336925 w310462
      obtain ⟨C'', w977652, w202067⟩ := w227329 D y w336925
      by_cases h : C'' = C
      · exact h ▸ w202067
      · exact absurd (Set.mem_iUnion₂.mpr ⟨C'', ⟨w977652, h⟩, w202067⟩) w310462
  have w316981 : x ∈ (⟨(U : Set ↥X) ∩ Bᶜ, U.isOpen.inter w986679.isOpen_compl⟩ : X.Opens) :=
    ⟨hxU, hxB⟩
  obtain ⟨V, hxV, w525143⟩ := Scheme.w419453 w316981
  have hVU : (V : X.Opens) ≤ U := fun y hy => (w525143 hy).1
  have w221249 : ∀ y : ↥X, y ∈ (V : X.Opens) → y ∉ B := fun y hy => (w525143 hy).2
  have w149565 : w360251 D (V : X.Opens) = (c₀.v243971 hVU).w230504 {j} :=
    w575961 hVU c₀ D {j} w641463
  have w170526 : ∀ y : X, y ∈ (V : X.Opens) → y ∈ (D.support : Set X) → y ∈ C :=
    fun y hy w336925 => w236528 y w336925 (w221249 y hy)
  have key : ∀ W : X.affineOpens, (W : X.Opens) ≤ (V : X.Opens) →
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨C, hC.v468056⟩ : Closeds ↥X)).ideal W = D.ideal W := by
    intro W hWV
    have w102958 : w360251 D (W : X.Opens)
        = ((c₀.v243971 hVU).v243971 hWV).w230504 {j} :=
      w575961 hWV (c₀.v243971 hVU) D {j} w149565
    exact w886043 D hC.v468056 hC.w291311 W.2
      ((c₀.v243971 hVU).v243971 hWV) {j} w102958
      (fun y hy w336925 => w170526 y (hWV hy) w336925)
  refine ⟨(V : X.Opens), V.2, hxV, n, c₀.v243971 hVU, j, w149565, w170526, key V le_rfl, ?_, ?_⟩
  · intro W hWV
    exact key W hWV
  · intro y hy
    rw [w259104
        (Scheme.IdealSheafData.vanishingIdeal (⟨C, hC.v468056⟩ : Closeds ↥X)) y V hy,
      w259104 D y V hy, key V le_rfl]

theorem w161434 [TopologicalSpace.NoetherianSpace ↥X]
    (hC : w504665 D C) (p : X ⟶ Spec (CommRingCat.of k))
    (hloc : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ) (c : w624375 p U n),
      w360251 D U = ⊤ ∨ ∃ j : Fin n, w360251 D U = c.w230504 {j})
    (x : X) (hx : x ∈ C) :
    w787969 (Scheme.IdealSheafData.vanishingIdeal
      (⟨C, hC.v468056⟩ : TopologicalSpace.Closeds ↥X)) x = w787969 D x := by
  obtain ⟨V, hV, hxV, n, c, j, -, -, -, -, w180757⟩ := hC.w823427 p hloc x hx
  exact w180757 x hxV

end w504665

end w947660
