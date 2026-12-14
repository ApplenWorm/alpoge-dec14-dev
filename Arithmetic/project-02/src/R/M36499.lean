import Mathlib
import R.M92452
import R.M17303
import R.M25534
import R.M73586
import R.M47406
import R.M43716
import R.M66304
import R.M97060
import R.M91027
import R.M42939
import R.M20838
import R.M19847
import R.M99152
import R.M25883
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace w947660

theorem w748714 {α : Type*} [TopologicalSpace α]
    [TopologicalSpace.NoetherianSpace α] (A : Set α) (hA : IsClosed A) (C : Set α)
    (hC : IsIrreducible C) (hCA : C ⊆ A)
    (hmax : ∀ C' : Set α, IsIrreducible C' → C ⊆ C' → C' ⊆ A → C' = C) :
    ∃ O : Set α, IsOpen O ∧ (O ∩ A).Nonempty ∧ O ∩ A ⊆ C := by
  classical
  obtain ⟨S, hirr, hsup⟩ :=
    TopologicalSpace.NoetherianSpace.exists_finset_irreducible
      (⟨A, hA⟩ : TopologicalSpace.Closeds α)
  have hcoe : ∀ S' : Finset (TopologicalSpace.Closeds α),
      ((S'.sup id : TopologicalSpace.Closeds α) : Set α) = ⋃ k ∈ S', (k : Set α) := by
    intro S'
    refine Finset.induction_on S' ?_ ?_
    · simp
    · intro a S'' _ ih
      simp [Finset.sup_insert, ih]
  have hA' : A = ⋃ k ∈ S, (k : Set α) :=
    (congrArg (fun s : TopologicalSpace.Closeds α => (s : Set α)) hsup).trans (hcoe S)
  obtain ⟨T, w954161⟩ : ∃ T : Finset (TopologicalSpace.Closeds α),
      T = S.filter (fun k : TopologicalSpace.Closeds α => ¬ ((k : Set α) ⊆ C)) := ⟨_, rfl⟩
  have w920028 : ∀ k : TopologicalSpace.Closeds α,
      k ∈ T ↔ k ∈ S ∧ ¬ ((k : Set α) ⊆ C) := by
    intro k
    rw [w954161]
    exact Finset.mem_filter
  have w344921 : IsClosed (⋃ k ∈ T, (k : Set α)) :=
    Set.Finite.isClosed_biUnion (Finset.finite_toSet _) (fun k _ => k.2)
  refine ⟨(⋃ k ∈ T, (k : Set α))ᶜ, w344921.isOpen_compl, ?_, ?_⟩
  · by_contra hemp
    have w372289 : A ⊆ ⋃ k ∈ T, (k : Set α) := by
      intro z hz
      by_contra hz'
      exact hemp ⟨z, hz', hz⟩
    obtain ⟨s, w941848, hCs⟩ :=
      isIrreducible_iff_sUnion_isClosed.mp hC
        (T.image fun k : TopologicalSpace.Closeds α => (k : Set α))
        (by
          intro z hz
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hz
          exact k.2)
        (by
          refine hCA.trans (w372289.trans ?_)
          intro z hz
          obtain ⟨k, hk, w579332⟩ := Set.mem_iUnion₂.mp hz
          exact Set.mem_sUnion.mpr
            ⟨(k : Set α), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk), w579332⟩)
    obtain ⟨k, w602379, rfl⟩ := Finset.mem_image.mp w941848
    have w302204 : k ∈ S := ((w920028 k).mp w602379).1
    have w976842 : (k : Set α) ⊆ A := by
      rw [hA']
      exact fun z hz => Set.mem_iUnion₂.mpr ⟨k, w302204, hz⟩
    exact ((w920028 k).mp w602379).2 (le_of_eq (hmax (k : Set α) (hirr ⟨k, w302204⟩) hCs w976842))
  · rintro z ⟨w490566, w338755⟩
    rw [hA'] at w338755
    obtain ⟨k, w302204, w579332⟩ := Set.mem_iUnion₂.mp w338755
    by_cases hk : (k : Set α) ⊆ C
    · exact hk w579332
    · exact absurd (Set.mem_iUnion₂.mpr ⟨k, (w920028 k).mpr ⟨w302204, hk⟩, w579332⟩) w490566

theorem w072806 {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (p : α → Prop) (q : β → Prop) (f : α → β) (e : {x : α // p x} ≃ₜ {y : β // q y})
    (he : ∀ x : {x : α // p x}, ((e x : β)) = f (x : α))
    (ξ : β) (hξ : q ξ) (y : α) (hy : p y) (hs : f y ∈ closure ({ξ} : Set β)) :
    ∃ x : α, p x ∧ f x = ξ ∧ y ∈ closure ({x} : Set α) := by
  refine ⟨((e.symm ⟨ξ, hξ⟩ : {x : α // p x}) : α), (e.symm ⟨ξ, hξ⟩).2, ?_, ?_⟩
  · have h1 := he (e.symm ⟨ξ, hξ⟩)
    rw [← h1]
    simp
  · have h2 : ((e ⟨y, hy⟩ : {z : β // q z}) : β) ∈ closure ({ξ} : Set β) := by
      rw [he ⟨y, hy⟩]
      exact hs
    have h3 : (e ⟨y, hy⟩) ∈ closure ({(⟨ξ, hξ⟩ : {z : β // q z})} : Set {z : β // q z}) := by
      rw [closure_subtype, Set.image_singleton]
      exact h2
    have h4 := Set.mem_image_of_mem (⇑e.symm) h3
    rw [e.symm.image_closure, Set.image_singleton, Homeomorph.symm_apply_apply] at h4
    have h5 := closure_subtype.mp h4
    rwa [Set.image_singleton] at h5

theorem w722203 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : w718279 π Z) (ξ : ↥X) (hξ : ξ ∉ Z.support)
    (y : ↥X') (hy : π y ∉ Z.support) (hs : π y ∈ closure ({ξ} : Set ↥X)) :
    ∃ x : ↥X', π x = ξ ∧ y ∈ closure ({x} : Set ↥X') := by
  have h1 := h.v243971 Z.support.compl
  rw [w350967 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.w468931
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have w474137 : ξ ∈ Z.support.compl := hξ
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  obtain ⟨x, -, hx1, hx2⟩ :=
    w072806 (fun a : ↥X' => a ∈ (π ⁻¹ᵁ Z.support.compl))
      (fun b : ↥X => b ∈ Z.support.compl) (fun a => (⇑π.base) a) e he ξ w474137 y hy' hs
  exact ⟨x, hx1, hx2⟩

theorem w149263 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (h : w718279 π Z) (x y : ↥X')
    (hx : π x ∉ Z.support) (hy : π y ∉ Z.support) (hxy : π x = π y) : x = y := by
  have h1 := h.v243971 Z.support.compl
  rw [w350967 Z] at h1
  have hiso : IsIso (π ∣_ Z.support.compl) := h1.w468931
  obtain ⟨e, he⟩ : ∃ e : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)} ≃ₜ
      {b : ↥X // b ∈ Z.support.compl},
      ∀ a : {a : ↥X' // a ∈ (π ⁻¹ᵁ Z.support.compl)},
        ((e a : ↥X)) = (⇑π.base) (a : ↥X') :=
    ⟨Scheme.homeoOfIso (asIso (π ∣_ Z.support.compl)),
      fun a => morphismRestrict_base_coe π Z.support.compl a⟩
  have hx' : x ∈ (π ⁻¹ᵁ Z.support.compl) := hx
  have hy' : y ∈ (π ⁻¹ᵁ Z.support.compl) := hy
  have key : e ⟨x, hx'⟩ = e ⟨y, hy'⟩ := by
    apply Subtype.ext
    rw [he ⟨x, hx'⟩, he ⟨y, hy'⟩]
    exact hxy
  exact congrArg Subtype.val (e.injective key)

theorem w033724 {X X' : Scheme.{u}} (π : X' ⟶ X)
    (Z : X.IdealSheafData) (y : ↥X') (hy : π y ∉ Z.support) :
    y ∉ (w642662 π Z).support := by
  have h1 : (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X')
      = ⇑π.base ⁻¹' ((Z.support : TopologicalSpace.Closeds ↥X) : Set ↥X) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  intro hmem
  have w455385 : y ∈ (((Z.comap π).support : TopologicalSpace.Closeds ↥X') : Set ↥X') := hmem
  rw [h1] at w455385
  exact hy w455385

theorem w361089 :
    ∀ (T : w933046.{u}), T.v225906 →
      ∀ (Z : T.scheme.IdealSheafData),
        AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp Z.subschemeι T.w011900) →
        w537593 T.w011900 Z T.boundary →
        ∀ (X' : Scheme.{u}) (π : X' ⟶ T.scheme), w718279 π Z →
          ∀ D ∈ T.boundary,
            ∀ C' : Set ↥X',
              w127129 C' (↑(w138317 π Z D).support : Set ↥X') →
              ∃ (η' : ↥X') (C : Set ↥T.scheme),
                C' = closure ({η'} : Set ↥X') ∧
                η' ∉ (w642662 π Z).support ∧
                w127129 C (↑D.support : Set ↥T.scheme) ∧
                ¬ C ⊆ (↑Z.support : Set ↥T.scheme) ∧
                C = closure ({π η'} : Set ↥T.scheme) := by
  intro T hT Z w216696 w701728 X' π hπ D w526477 C' hC'
  have w549339 : AlgebraicGeometry.IsNoetherian T.scheme := hT.v980632
  have w066091 : AlgebraicGeometry.IsNoetherian X' := w090975 hπ
  have w223657 : AlgebraicGeometry.IsLocallyNoetherian X' := inferInstance
  have w585294 : TopologicalSpace.NoetherianSpace ↥X' := inferInstance
  obtain ⟨w378704, w175699, w290672⟩ := hC'
  have hcont : Continuous (⇑π.base) := π.continuous
  have w087135 : IsClosed (↑(w138317 π Z D).support : Set ↥X') :=
    (w138317 π Z D).support.2
  have w478351 : (↑(w138317 π Z D).support : Set ↥X')
      = closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) :=
    w805578 π Z D
  have w978280 : IsClosed C' := by
    have h1 : closure C' = C' :=
      w290672 (closure C') w378704.closure subset_closure
        (w087135.closure_subset_iff.mpr w175699)
    rw [← h1]
    exact isClosed_closure
  obtain ⟨η', hgen⟩ := QuasiSober.sober w378704 w978280
  have w751153 : closure ({η'} : Set ↥X') = C' := hgen
  obtain ⟨O, w420667, w313416, w916612⟩ :=
    w748714 (↑(w138317 π Z D).support : Set ↥X')
      w087135 C' w378704 w175699 w290672
  obtain ⟨w, w322930, w945463⟩ := w313416
  have w056385 : w ∈ closure (⇑π.base ⁻¹'
      ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
    rw [← w478351]; exact w945463
  obtain ⟨a, w278159, w772803⟩ := mem_closure_iff.mp w056385 O w420667 w322930
  have w563416 : (⇑π.base) a
      ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := w772803
  have haS : a ∈ (↑(w138317 π Z D).support : Set ↥X') := by
    rw [w478351]
    exact subset_closure w772803
  have w400272 : a ∈ C' := w916612 ⟨w278159, haS⟩
  have hVopen : IsOpen ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') :=
    (π ⁻¹ᵁ Z.support.compl).isOpen
  have w611282 : a ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := w563416.2
  have w548291 : η' ∈ ((π ⁻¹ᵁ Z.support.compl : X'.Opens) : Set ↥X') := by
    have h1 : a ∈ closure ({η'} : Set ↥X') := by rw [w751153]; exact w400272
    obtain ⟨z, hzV, hz⟩ := mem_closure_iff.mp h1 _ hVopen w611282
    have hz' : z = η' := hz
    rwa [hz'] at hzV
  have w056160 : (⇑π.base) η' ∉ (↑Z.support : Set ↥T.scheme) := w548291
  have w254599 : η' ∈ (↑(w138317 π Z D).support : Set ↥X') := by
    refine w175699 ?_
    rw [← w751153]
    exact subset_closure rfl
  have w107012 : (⇑π.base) η' ∈ (↑D.support : Set ↥T.scheme) := by
    have h2 : η' ∈ closure (⇑π.base ⁻¹'
        ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme))) := by
      rw [← w478351]; exact w254599
    have h3 : closure (⇑π.base ⁻¹'
          ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)))
        ⊆ ⇑π.base ⁻¹' (↑D.support : Set ↥T.scheme) :=
      closure_minimal (Set.preimage_mono Set.sdiff_subset)
        (IsClosed.preimage hcont D.support.2)
    exact h3 h2
  have w714616 : IsIrreducible (closure ({((⇑π.base) η')} : Set ↥T.scheme)) :=
    isIrreducible_singleton.closure
  have w535141 : closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ (↑D.support : Set ↥T.scheme) :=
    closure_minimal (Set.singleton_subset_iff.mpr w107012) D.support.2
  have w357194 : ∀ C₂ : Set ↥T.scheme, IsIrreducible C₂ →
      closure ({((⇑π.base) η')} : Set ↥T.scheme) ⊆ C₂ →
      C₂ ⊆ (↑D.support : Set ↥T.scheme) →
      C₂ = closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
    intro C₂ w823030 w791161 w159791
    obtain ⟨ξ, w258076⟩ := QuasiSober.sober w823030.closure isClosed_closure
    have w887064 : closure ({ξ} : Set ↥T.scheme) = closure C₂ := w258076
    have w240475 : ξ ∈ (↑D.support : Set ↥T.scheme) := by
      have h4 : ξ ∈ closure C₂ := by rw [← w887064]; exact subset_closure rfl
      exact (closure_minimal w159791 D.support.2) h4
    have hspec : (⇑π.base) η' ∈ closure ({ξ} : Set ↥T.scheme) := by
      rw [w887064]
      exact subset_closure (w791161 (subset_closure rfl))
    have w348388 : ξ ∉ (↑Z.support : Set ↥T.scheme) := by
      intro hmem
      exact w056160 ((closure_minimal (Set.singleton_subset_iff.mpr hmem) Z.support.2) hspec)
    obtain ⟨x, hx1, hx2⟩ :=
      w722203 π Z hπ ξ w348388 η' w056160 hspec
    have w132172 : (⇑π.base) x = ξ := hx1
    have w940419 : (⇑π.base) x
        ∈ ((↑D.support : Set ↥T.scheme) \ (↑Z.support : Set ↥T.scheme)) := by
      rw [w132172]
      exact ⟨w240475, w348388⟩
    have hxS : x ∈ (↑(w138317 π Z D).support : Set ↥X') := by
      rw [w478351]
      exact subset_closure w940419
    have w476129 : closure ({x} : Set ↥X') ⊆ (↑(w138317 π Z D).support : Set ↥X') :=
      closure_minimal (Set.singleton_subset_iff.mpr hxS) w087135
    have w804401 : C' ⊆ closure ({x} : Set ↥X') := by
      rw [← w751153]
      exact closure_minimal (Set.singleton_subset_iff.mpr hx2) isClosed_closure
    have heq : closure ({x} : Set ↥X') = C' :=
      w290672 (closure ({x} : Set ↥X')) isIrreducible_singleton.closure w804401 w476129
    have w298559 : x ∈ closure ({η'} : Set ↥X') := by
      rw [w751153, ← heq]
      exact subset_closure rfl
    have w102701 : (⇑π.base) x ∈ closure (⇑π.base '' ({η'} : Set ↥X')) :=
      image_closure_subset_closure_image hcont ⟨x, w298559, rfl⟩
    rw [Set.image_singleton] at w102701
    have w353267 : ξ ∈ closure ({((⇑π.base) η')} : Set ↥T.scheme) := by
      rw [← w132172]; exact w102701
    refine Set.Subset.antisymm ?_ w791161
    refine subset_trans subset_closure ?_
    rw [← w887064]
    exact closure_minimal (Set.singleton_subset_iff.mpr w353267) isClosed_closure
  have hcomp : w127129 (closure ({((⇑π.base) η')} : Set ↥T.scheme))
      (↑D.support : Set ↥T.scheme) := ⟨w714616, w535141, w357194⟩
  refine ⟨η', closure ({((⇑π.base) η')} : Set ↥T.scheme), w751153.symm,
    w033724 π Z η' w056160, hcomp, ?_, rfl⟩
  intro hsub
  exact w056160 (hsub (subset_closure rfl))

end w947660

end
