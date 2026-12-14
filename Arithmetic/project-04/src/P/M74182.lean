import P.M40020

namespace w439130.w705092.Order

variable {d : ℕ}

private noncomputable def w034309 (i : Fin d) : v895175 d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem w325802 (i k : Fin d) : w034309 i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem w769185 (i : Fin d) (l : List (Fin d)) :
    w034309 i (v333374 l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [v333374]
  | cons a l ih =>
    have hw : v333374 (a :: l) = gen a * v333374 l := by simp [v333374]
    rw [hw, map_mul, ih, w325802, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem w150243 (i : Fin d) (P : Finset (Fin d)) :
    w034309 i (v394181 P) = if i ∈ P then -1 else 1 := by
  rw [v394181, w769185]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem w353758 : w550809 := by
  intro d P
  refine ⟨fun w713276 huniv hmem => ?_, fun w800715 => ?_⟩
  · obtain ⟨i, hi⟩ := w713276
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (w034309 i) hn
    have hj' := congrArg (w034309 j) hn
    rw [map_zpow, w150243, w150243] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have w063764 := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine w063764.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact w800715 a ha b hb
    have w264725 : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [v394181, v394181, v394181, v333374, v333374, v333374, w264725, ← List.prod_append, ← List.map_append,
      hsplit]

end w439130.w705092.Order
