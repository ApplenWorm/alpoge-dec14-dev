import P.M83051
import P.M32220
import P.M68894

namespace w439130.w902588

open scoped Classical

theorem w006194 : w886876 := by
  intro w181890 w730030 w114902 w883164 hI w065424 w512847 hM hFE hA hC hR k F _ _ _ _ P Q hg hPQ
  set E : v211053 k F := Finsupp.single Q 1 - Finsupp.single P 1 with hE
  have w744559 : E.v957260 = 0 := by rw [hE, v211053.w670036, v211053.w221478, v211053.w221478]; ring
  have hl := w114902 k F E (by rw [w744559, hg]; norm_num)
  rw [w744559, hg] at hl
  have w713276 : w169090 k E ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hl; norm_num at hl
  obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w713276
  rw [hI k F] at hxE
  have w112245 : ∀ R : w877358 k F, -(E R) ≤ R.v121985 x := fun R => (hxE R).resolve_left hx0
  have hD0 : ∀ R : w877358 k F, (v964276 k x + E) R = 0 := by
    have hnn : ∀ R, 0 ≤ (v964276 k x + E) R := by
      intro R; rw [Finsupp.add_apply, v432712 w512847 hx0]; have := w112245 R; omega
    have hsum : (v964276 k x + E).v957260 = 0 := by rw [v211053.w763942, w065424 k F x hx0, w744559]; ring
    intro R
    by_contra w221876
    have hmem : R ∈ (v964276 k x + E).support := Finsupp.mem_support_iff.mpr w221876
    unfold v211053.v957260 Finsupp.sum at hsum
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun R _ => hnn R)).mp hsum R hmem
    exact w221876 this
  have w261864 : ∀ R : w877358 k F, R.v121985 x = -(E R) := by
    intro R; have := hD0 R; rw [Finsupp.add_apply, v432712 w512847 hx0] at this; omega
  have w203611 : E P = -1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg hPQ.symm, if_pos rfl]; norm_num
  have w089491 : E Q = 1 := by
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_pos rfl, if_neg hPQ]; norm_num
  have w120792 : ∀ R, R ≠ P → R ≠ Q → E R = 0 := by
    intro R h1 h2
    rw [hE, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply, if_neg (Ne.symm h2),
      if_neg (Ne.symm h1)]; norm_num
  have hxP : P.v121985 x = 1 := by rw [w261864, w203611]; norm_num
  have hxQ : Q.v121985 x = -1 := by rw [w261864, w089491]
  refine ⟨x, hxP, hxQ, fun R h1 h2 => by rw [w261864, w120792 R h1 h2]; norm_num, ?_⟩
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c ≠ 0 := by rintro rfl; exact hx0 (by simpa using hc)
    rw [hc, hC k F P c hc0] at hxP
    norm_num at hxP
  obtain ⟨_, w937357⟩ := w883164 k F x hnc
  have w701372 : v964276 k x = Finsupp.single P 1 - Finsupp.single Q 1 := by
    ext R
    rw [v432712 w512847 hx0, w261864, hE]
    simp only [Finsupp.sub_apply]
    ring
  have hpd : (v964276 k x).w438562 = 1 := by
    rw [w701372]
    unfold v211053.w438562
    rw [Finsupp.sum_of_support_subset _ (s := {P, Q}) ?_ _ (fun _ _ => by simp)]
    · rw [Finset.sum_pair hPQ]
      simp [Finsupp.single_apply, hPQ, hPQ.symm]
    · intro R hR
      rw [Finsupp.mem_support_iff] at hR
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra h
      push_neg at h
      apply hR
      simp [Finsupp.single_apply, Ne.symm h.1, Ne.symm h.2]
  rw [hpd] at w937357
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp (by exact_mod_cast w937357.symm)

end w439130.w902588
