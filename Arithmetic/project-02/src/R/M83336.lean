import Mathlib
import R.M00076
import R.M09965
import R.M42499
import R.M17658
import R.M94147
import R.M04777

open AlgebraicGeometry CategoryTheory

universe u

namespace w947660

variable {X Y : Scheme.{u}}

private theorem w694727 {ι : Type*} (s : Finset ι) (F : ι → X.IdealSheafData)
    (h : Y ⟶ X) : (∏ i ∈ s, F i).comap h = ∏ i ∈ s, (F i).comap h := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Scheme.IdealSheafData.w918994, ih]

theorem w654500 (h : Y ⟶ X) (J : X.IdealSheafData) (U : X.Opens) :
    (J.comap h).comap (h ⁻¹ᵁ U).ι = (J.comap U.ι).comap (h ∣_ U) := by
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, morphismRestrict_ι]

theorem w891727 (h : Y ⟶ X) (E : List X.IdealSheafData)
    (M : X.IdealSheafData) (hM : (M.support : Set X) ⊆ ⋃ D ∈ E, (D.support : Set X)) :
    ((M.comap h).support : Set Y) ⊆
      ⋃ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), (D.support : Set Y) := by
  intro y hy
  have hy' : h.base y ∈ (M.support : Set X) := Scheme.IdealSheafData.w987728.mp hy
  obtain ⟨D, hD, w492350⟩ := Set.mem_iUnion₂.mp (hM hy')
  refine Set.mem_iUnion₂.mpr ⟨D.comap h, List.mem_map.mpr ⟨D, hD, rfl⟩, ?_⟩
  exact Scheme.IdealSheafData.w987728.mpr w492350

theorem w872467.v663963 {E : List X.IdealSheafData} {M : X.IdealSheafData}
    (hM : w872467 E M) (h : Y ⟶ X) :
    w872467 (E.map (fun D : X.IdealSheafData => D.comap h)) (M.comap h) := by
  intro y
  obtain ⟨U, hU, a, ha⟩ := hM (h.base y)
  have hlen : (E.map (fun D : X.IdealSheafData => D.comap h)).length = E.length := by simp
  refine ⟨h ⁻¹ᵁ U, hU, fun i => a (Fin.cast hlen i), ?_⟩
  have w515234 : ∀ i : Fin (E.map (fun D : X.IdealSheafData => D.comap h)).length,
      (E.map (fun D : X.IdealSheafData => D.comap h)).get i
        = (E.get (Fin.cast hlen i)).comap h := by
    intro i
    simp [List.get_eq_getElem]
  have w220495 : ∀ i : Fin E.length,
      (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U)
        = ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i := by
    intro i
    rw [Scheme.IdealSheafData.w074049, ← w654500 h (E.get i) U]
  have w728137 : (∏ i : Fin E.length, (((E.get i).comap U.ι) ^ a i).comap (h ∣_ U))
      = ∏ i : Fin E.length, ((E.get i).comap h).comap (h ⁻¹ᵁ U).ι ^ a i :=
    Finset.prod_congr rfl (fun i _ => w220495 i)
  rw [w654500 h M U, ha, w694727, w728137,
    ← Fin.prod_congr'
      (fun j : Fin E.length => ((E.get j).comap h).comap (h ⁻¹ᵁ U).ι ^ a j) hlen]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [w515234 i]

theorem w759861 (h : Y ⟶ X) (hg : GeneralizingMap (fun y : Y => h.base y))
    (E : List X.IdealSheafData) (N : X.IdealSheafData)
    (hN : ∀ D ∈ E, ∀ C : Set X, IsIrreducible C → C ⊆ (D.support : Set X) →
      (∀ C' : Set X, IsIrreducible C' → C' ⊆ (D.support : Set X) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ (N.support : Set X)) :
    ∀ D ∈ E.map (fun D : X.IdealSheafData => D.comap h), ∀ C : Set Y, IsIrreducible C →
      C ⊆ (D.support : Set Y) →
      (∀ C' : Set Y, IsIrreducible C' → C' ⊆ (D.support : Set Y) → C ⊆ C' → C' ⊆ C) →
      ¬ C ⊆ ((N.comap h).support : Set Y) := by
  rintro D' hD' C hC w535141 w357194 w226095
  obtain ⟨D, hD, w065424⟩ := List.mem_map.mp hD'
  have w704827 : D' = D.comap h := w065424.symm
  subst w704827
  have w646953 : IsClosed C := by
    rw [← closure_subset_iff_isClosed]
    exact w357194 (closure C) hC.closure
      (closure_minimal w535141 (D.comap h).support.isClosed) subset_closure
  obtain ⟨ξ, hξ⟩ := QuasiSober.sober hC w646953
  have w353267 : ξ ∈ C := by
    rw [← hξ]
    exact subset_closure (Set.mem_singleton ξ)
  have hxD : h.base ξ ∈ (D.support : Set X) :=
    Scheme.IdealSheafData.w987728.mp (w535141 w353267)
  have w254376 : h.base ξ ∈ (N.support : Set X) :=
    Scheme.IdealSheafData.w987728.mp (w226095 w353267)
  refine hN D hD (closure ({h.base ξ} : Set X)) isIrreducible_singleton.closure
    (closure_minimal (Set.singleton_subset_iff.mpr hxD) D.support.isClosed) ?_
    (closure_minimal (Set.singleton_subset_iff.mpr w254376) N.support.isClosed)
  intro C'' hC'' w896887 hsub
  obtain ⟨η, hη⟩ := QuasiSober.sober hC''.closure isClosed_closure
  have w666019 : η ∈ closure C'' := by
    rw [← hη]
    exact subset_closure (Set.mem_singleton η)
  have w282593 : η ∈ (D.support : Set X) :=
    closure_minimal w896887 D.support.isClosed w666019
  have w845108 : η ⤳ h.base ξ := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hη]
    exact subset_closure (hsub (subset_closure (Set.mem_singleton _)))
  obtain ⟨w005195, w191256, w571646⟩ := hg w845108
  have w235209 : h.base w005195 = η := w571646
  have w897761 : w005195 ∈ ((D.comap h).support : Set Y) := by
    refine Scheme.IdealSheafData.w987728.mpr ?_
    rw [w235209]
    exact w282593
  have w682047 : closure ({w005195} : Set Y) ⊆ ((D.comap h).support : Set Y) :=
    closure_minimal (Set.singleton_subset_iff.mpr w897761) (D.comap h).support.isClosed
  have w304556 : C ⊆ closure ({w005195} : Set Y) := by
    rw [← hξ]
    exact closure_minimal
      (Set.singleton_subset_iff.mpr (specializes_iff_mem_closure.mp w191256)) isClosed_closure
  have w471838 : closure ({w005195} : Set Y) ⊆ C :=
    w357194 (closure ({w005195} : Set Y)) isIrreducible_singleton.closure w682047 w304556
  have w180035 : w005195 ∈ C := w471838 (subset_closure (Set.mem_singleton _))
  have hspec : ξ ⤳ w005195 := by
    refine specializes_iff_mem_closure.mpr ?_
    rw [hξ]
    exact w180035
  have w972290 : h.base ξ ⤳ h.base w005195 := hspec.map h.continuous
  have w867142 : η ∈ closure ({h.base ξ} : Set X) := by
    rw [← w235209]
    exact specializes_iff_mem_closure.mp w972290
  intro z hz
  have w100591 : z ∈ closure C'' := subset_closure hz
  rw [← hη] at w100591
  exact closure_minimal (Set.singleton_subset_iff.mpr w867142) isClosed_closure w100591

theorem w790974 (h : Y ⟶ X)
    (hg : GeneralizingMap (fun y : Y => h.base y)) {E : List X.IdealSheafData}
    {I M N : X.IdealSheafData} (hs : w879862 E I M N) :
    w879862 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) where
  eq_mul := by rw [hs.eq_mul, Scheme.IdealSheafData.w918994]
  w555017 := w891727 h E M hs.w555017
  monomial := hs.monomial.v663963 h
  w716046 := w759861 h hg E N hs.w716046

theorem w277721 (h : Y ⟶ X) [AlgebraicGeometry.Flat h] :
    GeneralizingMap (fun y : Y => h.base y) :=
  AlgebraicGeometry.Flat.generalizingMap h

theorem w566906 (h : Y ⟶ X) [AlgebraicGeometry.Flat h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : w879862 E I M N) :
    w879862 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  w790974 h (w277721 h) hs

theorem w310435 (h : Y ⟶ X) [AlgebraicGeometry.Smooth h]
    {E : List X.IdealSheafData} {I M N : X.IdealSheafData} (hs : w879862 E I M N) :
    w879862 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) := by
  have : AlgebraicGeometry.Flat h := inferInstance
  exact w566906 h hs

namespace w879862

theorem w935505 {E : List X.IdealSheafData} {I M N : X.IdealSheafData}
    (hs : w879862 E I M N) (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] :
    w879862 (E.map (fun D : X.IdealSheafData => D.comap h)) (I.comap h) (M.comap h)
      (N.comap h) :=
  w310435 h hs

end w879862

end w947660
