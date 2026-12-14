import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w467724 : w262456 := by
  intro hC hI hP hG hA hL hF hB L Ω F _ _ _ _ _ b hb _ w z hw W hW
  have fin := (hC.w438562 Ω F z ((hI L Ω F b hb w z).2 hw).2.2.1).1
  obtain ⟨n, v, inj, w573381⟩ := hL L Ω F b hb z (hP L Ω F b hb w z hw).2.1 fin
  obtain ⟨i, rfl⟩ := (w573381 w).1 hw
  obtain ⟨r, e, rfl, on⟩ := hF L Ω F b hb z _ v fin w573381 W hW
  obtain ⟨C, hC'⟩ := hB L Ω F b hb _ z hw r e (Fintype.linearIndependent_iff.2 fun a ha j => b.zero_iff.1
    (nonpos_iff_eq_zero.1 ((Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)).trans
      ((on a).ge.trans (w246239.2 fun l => by simp [ha])))))
  have p : 0 < max 1 C := lt_max_of_lt_left zero_lt_one
  obtain ⟨u, hu⟩ := hA L Ω F b hb _ v inj (fun l => (hG L Ω F b hb _ z ((w573381 _).2 ⟨l, rfl⟩)).2.2 inferInstance)
    (Pi.single i 1) _ (inv_pos.2 p)
  have u1 : v i u = 1 := by
    simpa using (v i).map_one_add_of_lt (x := u - 1) (by
      simpa using (hu i).trans_le (inv_le_one_of_one_le₀ (le_max_left _ _)))
  have u0 : u ≠ 0 := fun h => by simp [h] at u1
  have nm : ∀ q ∈ Submodule.span Ω (Set.range e), w223440 v (u * q) = v i q := fun q hq => by
    refine le_antisymm (w246239.2 fun l => ?_) (by simpa [u1] using w123788 v (u * q) i)
    rw [map_mul]
    by_cases h : l = i
    · simp [h, u1]
    · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hq
      have h1 := (hu l).le
      rw [Pi.single_eq_of_ne h, sub_zero] at h1
      refine (mul_le_mul' h1 ((w123788 v _ l).trans ((on a).trans_le (Finset.sup_le fun j _ =>
        (hC' a j).trans (mul_le_mul_left (le_max_right 1 C) _))))).trans (inv_mul_cancel_left₀ p.ne' _).le
  obtain ⟨s, ε, h1, h2⟩ := hF L Ω F b hb z _ v fin w573381 ((Submodule.span Ω (Set.range e)).map (LinearMap.mulLeft Ω u))
    inferInstance
  have : ∀ j, ∃ q ∈ Submodule.span Ω (Set.range e), u * q = ε j := fun j => h1.le (Submodule.subset_span ⟨j, rfl⟩)
  choose q w087246 w105579 using this
  refine ⟨s, q, Submodule.map_injective_of_injective (f := LinearMap.mulLeft Ω u) (mul_right_injective₀ u0) ?_,
    fun a => ?_⟩
  · rw [← h1, Submodule.map_span, ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext w105579))
  · rw [← h2 a, ← nm _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (w087246 j)), Finset.mul_sum]
    simp only [mul_smul_comm, w105579]

end w439130.w902588.w984841
