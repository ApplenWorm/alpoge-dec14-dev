import P.M76733
import P.M32220

noncomputable section

namespace w439130.w902588.v819083

open Module IntermediateField
open scoped Classical

theorem w166267 : w577324 := by
  intro w537204 k F E _ _ _ _ _ _ _ j t ht
  have hC := w537204.w482450
  letI : Algebra F E := (j : F →+* E).toAlgebra
  have : IsScalarTower k F E := IsScalarTower.of_algebraMap_eq (fun c => (j.commutes c).symm)
  have w674138 : FiniteDimensional F E := by
    let L : IntermediateField k E := j.fieldRange
    have hL : L ≠ ⊥ := by
      intro hbot
      obtain ⟨x1, hx1, -⟩ := w030724.w059386 (k := k) (F := F)
      have hm : j x1 ∈ L := ⟨x1, rfl⟩
      rw [hbot] at hm
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 hm
      have h1 : j x1 = j (algebraMap k F c) := by rw [j.commutes, hc]
      have h2 : x1 = algebraMap k F c := (RingHom.injective (j : F →+* E)) h1
      exact hx1 (h2 ▸ isAlgebraic_algebraMap c)
    obtain ⟨-, hfin⟩ := hC.w603287 k E L hL
    let e : F ≃ₐ[k] L := AlgEquiv.ofInjectiveField j
    letI : Algebra F L := ((e : F ≃+* L) : F →+* L).toAlgebra
    have : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq (fun f => rfl)
    have : Module.Finite F L := Module.Finite.of_surjective (Algebra.linearMap F L) e.surjective
    exact Module.Finite.trans L E
  have hM := hC.w633397
  have hA := hC.w252861
  have hK0 := hC.w041664
  have w512847 := hC.w907986
  have hV := hC.w701526
  have w846707 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have w891204 : ∀ c : k, t ≠ algebraMap k E c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  have := hC.w807625 k F
  obtain ⟨P0, hP0⟩ := Infinite.exists_notMem_finset
    (((w512847 k E t w846707).toFinset).image (fun Q : w877358 k E => Q.v746011 F))
  have hreg : ∀ Q : w877358 k E, Q.v746011 F = P0 → Q.v494659 0 t := by
    intro Q hQ
    have h1 : Q.v121985 t = 0 := by
      by_contra h2
      exact hP0 (Finset.mem_image.2 ⟨Q, (Set.Finite.mem_toFinset _).2 h2, hQ⟩)
    exact Or.inr h1.symm.le
  obtain ⟨S0, hS0, hsum⟩ := hC.w923216 k F E P0
  have w713276 : ∑ Q ∈ S0, Q.w444202 F ≠ 0 := by rw [hsum]; exact Module.finrank_pos.ne'
  obtain ⟨w828684, w307765⟩ := Finset.nonempty_of_sum_ne_zero w713276
  have w913897 : w828684.v746011 F = P0 := (hS0 w828684).2 w307765
  set c := w828684.val t with w839225
  set t' := t - algebraMap k E c with w536805
  have w758230 : t' ≠ 0 := fun h => w891204 c (sub_eq_zero.1 h)
  have w989221 : ∀ c' : k, t' ≠ algebraMap k E c' := by
    intro c' h
    apply w891204 (c' + c)
    rw [map_add, ← h, sub_add_cancel]
  have w202966 : ∀ Q : w877358 k E, Q.v746011 F = P0 → Q.v494659 0 t' :=
    fun Q hQ => Q.w305260 hM hA (hreg Q hQ) (Q.w133803 hK0 c)
  have w019129 : w828684.v494659 1 t' := w828684.w086193 hV (hreg w828684 w913897)
  set x := Algebra.norm F t' with w099048
  have hx0 : x ≠ 0 := Algebra.norm_ne_zero_iff.2 w758230
  choose S hS w472461 using fun P : w877358 k F => hC.w189089 k F E P t' w758230
  have hpos : 1 ≤ P0.v121985 x := by
    rw [w472461 P0]
    have hnn : ∀ Q ∈ S P0, 0 ≤ Q.v121985 t' :=
      fun Q hQ => (Q.w428718 w758230).1 (w202966 Q ((hS P0 Q).2 hQ))
    have w226460 : w828684 ∈ S P0 := (hS P0 w828684).1 w913897
    calc (1 : ℤ) ≤ w828684.v121985 t' := (w828684.w428718 w758230).1 w019129
      _ ≤ ∑ Q ∈ S P0, Q.v121985 t' := Finset.single_le_sum hnn w226460
  have w030912 : ∀ c' : k, x ≠ algebraMap k F c' := by
    intro c' h
    by_cases hc' : c' = 0
    · exact hx0 (by rw [h, hc', map_zero])
    · have h1 := hK0 k F P0 c' hc'
      rw [← h] at h1
      omega
  obtain ⟨D, hD⟩ := hC.w348956 k F x w030912
  refine ⟨⟨x, D, hD⟩, ?_⟩
  show finrank k⟮x⟯ F ≤ finrank k⟮t⟯ E
  obtain ⟨-, hpx⟩ := hC.w438562 k F x w030912
  obtain ⟨-, w167635⟩ := hC.w438562 k E t' w989221
  have hadj : (k⟮t'⟯ : IntermediateField k E) = k⟮t⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact sub_mem (mem_adjoin_simple_self k t) (IntermediateField.algebraMap_mem _ c)
    · rw [adjoin_simple_le_iff]
      have h1 := add_mem (mem_adjoin_simple_self k t') (IntermediateField.algebraMap_mem k⟮t'⟯ c)
      rwa [w536805, sub_add_cancel] at h1
  have key : (v964276 k x).w438562 ≤ (v964276 k t').w438562 := by
    simp only [v211053.w438562, Finsupp.sum]
    have w586911 : ∑ P ∈ (v964276 k x).support, max 0 (-(v964276 k x P)) ≤
        ∑ P ∈ (v964276 k x).support, ∑ Q ∈ S P, max 0 (-Q.v121985 t') := by
      apply Finset.sum_le_sum
      intro P _
      rw [v432712 w512847 hx0 P, w472461 P]
      apply max_le
      · exact Finset.sum_nonneg (fun Q _ => le_max_left _ _)
      · rw [← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum (fun Q _ => le_max_right _ _)
    have hdisj : ((v964276 k x).support : Set (w877358 k F)).PairwiseDisjoint S := by
      intro P _ P' _ w713276
      rw [Function.onFun, Finset.disjoint_left]
      intro Q hQ hQ'
      exact w713276 (((hS P Q).2 hQ).symm.trans ((hS P' Q).2 hQ'))
    rw [← Finset.sum_biUnion hdisj] at w586911
    refine w586911.trans ?_
    have w107372 := Finset.sum_filter_of_ne (s := (v964276 k x).support.biUnion S)
      (f := fun Q => max 0 (-Q.v121985 t')) (p := fun Q => Q ∈ (v964276 k t').support) (by
        intro Q _ hQ
        rw [Finsupp.mem_support_iff, v432712 w512847 w758230 Q]
        intro h0
        rw [h0] at hQ
        simp at hQ)
    rw [← w107372]
    calc _ ≤ ∑ Q ∈ (v964276 k t').support, max 0 (-Q.v121985 t') :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun Q hQ => (Finset.mem_filter.1 hQ).2)
            (fun Q _ _ => le_max_left _ _)
      _ = ∑ Q ∈ (v964276 k t').support, max 0 (-(v964276 k t' Q)) :=
          Finset.sum_congr rfl (fun Q _ => by rw [v432712 w512847 w758230 Q])
  rw [← hadj]
  have h := key
  rw [hpx, w167635] at h
  exact_mod_cast h

end w439130.w902588.v819083
