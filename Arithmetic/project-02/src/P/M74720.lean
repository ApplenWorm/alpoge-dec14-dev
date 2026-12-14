import P.M26430

namespace w439130.w902588

open scoped NNReal

theorem w800741 : w827311 := by
  classical
  intro hC w397415 hR L Ω _ _ _ t hb N p ⟨a, ha0, hp⟩
  obtain ⟨N', hNN', w854456, -⟩ := w397415 L Ω t hb N {a}
  have haN : a ∈ N'.1 := w854456 a (Finset.mem_singleton_self a)
  obtain ⟨w459568, π, hsurj, w789555, w472461⟩ := hR L Ω t hb N'
  have ha' : (⟨a, haN⟩ : N'.1) ≠ 0 := fun h => ha0 (congrArg Subtype.val h)
  have hfin := hC.w907986 L N'.1 ⟨a, haN⟩ ha'
  refine ⟨hfin.toFinset.image fun P => Classical.choose (hsurj P), fun b => ?_⟩
  by_cases h1 : b.1 a = 1
  · exact Or.inl (hp b h1)
  · right
    have hP : π b ∈ hfin.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro h0
      apply h1
      have hlg := w472461 b ⟨a, haN⟩
      rw [h0, Int.cast_zero, zero_mul] at hlg
      have w713276 : (b.1 a : ℝ) ≠ 0 := by
        rw [NNReal.coe_ne_zero]
        exact (Valuation.ne_zero_iff _).2 ha0
      have w463900 : Real.log (b.1 a : ℝ) = 0 := by
        simpa [w553964] using hlg
      rcases Real.log_eq_zero.1 w463900 with h | h | h
      · exact absurd h w713276
      · exact_mod_cast h
      · exact absurd h (by have := (b.1 a).2; linarith)
    refine ⟨_, Finset.mem_image_of_mem _ hP, fun x hx => ?_⟩
    exact (w789555 b _).1 (Classical.choose_spec (hsurj (π b))).symm x (hNN' hx)

end w439130.w902588
