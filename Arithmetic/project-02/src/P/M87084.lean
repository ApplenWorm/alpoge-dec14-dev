import P.M89898

noncomputable section

namespace w439130.w893729.v010040

open Module w902588 NumberField w848704
open scoped Classical

theorem w500011 : w724601 := by
  intro L F _ _ _ E _ _ _ P T D R n χ a hn hχ
  set φ : FinitePlace F → ℝ := fun l =>
    (R l : ℝ) * v558972 l + χ * (P.w444202 l - Real.log (l (n : F))) with hφ
  have w092302 := L.w023846 F P
  have w463900 := (L.plain F).2.2.2.2 n hn
  have hRs : (Function.support fun l : FinitePlace F => (R l : ℝ) * v558972 l).Finite := by
    refine R.support.finite_toSet.subset ?_
    intro l hl
    by_contra h
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
    exact hl (by simp [h])
  have hdiff : (Function.support fun l : FinitePlace F =>
      P.w444202 l - Real.log (l (n : F))).Finite := by
    refine (w092302.1.union w463900.1).subset ?_
    intro l hl
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hl (by simp [h.1, h.2])
  have w376265 : (Function.support fun l : FinitePlace F =>
      χ * (P.w444202 l - Real.log (l (n : F)))).Finite :=
    hdiff.subset (Function.support_mul_subset_right _ _)
  have w285404 : (Function.support φ).Finite := by
    refine (hRs.union w376265).subset ?_
    exact Function.support_add _ _
  obtain ⟨y, hyi, hyf⟩ := (L.plain E).1 T (fun _ => a) (fun v => D.t v * φ (D.fin v))
  refine ⟨y, ?_, hyi, hyf, ?_⟩
  · have hsub : (Function.support fun v => y (T.fin v)) ⊆ D.fin ⁻¹' Function.support φ := by
      intro v w573381
      simp only [Function.mem_support, hyf] at w573381
      simp only [Set.mem_preimage, Function.mem_support]
      intro h0
      exact w573381 (by rw [h0, mul_zero])
    exact (w285404.preimage' fun l _ => D.fibre l).subset hsub
  · have hsum : ∑ᶠ l, φ l = R.sum (fun l k => (k : ℝ) * v558972 l) +
        χ * (∑ᶠ l, P.w444202 l - ∑ᶠ l : FinitePlace F, Real.log (l (n : F))) := by
      rw [hφ, finsum_add_distrib hRs w376265, ← mul_finsum, finsum_sub_distrib w092302.1 w463900.1]
      congr 1
      rw [finsum_eq_sum_of_support_subset _ (s := R.support) ?_]
      · rfl
      · intro l hl
        by_contra h
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at h
        exact hl (by simp [h])
    have hle : ∑ᶠ l, φ l ≤ R.sum (fun l k => (k : ℝ) * v558972 l) +
        χ * (v341924 F + finrank ℚ F * Real.log n) := by
      rw [hsum, w463900.2]
      have := w092302.2
      have : χ * (∑ᶠ l, P.w444202 l) ≤ χ * v341924 F := mul_le_mul_of_nonneg_left this hχ
      nlinarith
    have w596599 := D.w424332 φ w285404
    have w418463 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    have w177687 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    have hinf : ∑ v : InfinitePlace E, (v.mult : ℝ) * y (T.inf v) = finrank ℚ E * a := by
      simp only [hyi]
      rw [← Finset.sum_mul]
      exact_mod_cast congrArg (fun k : ℕ => (k : ℝ) * a) InfinitePlace.sum_mult_eq
    have hfin : ∑ᶠ v, y (T.fin v) = finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F := by
      rw [eq_div_iff w418463.ne', mul_comm, ← w596599]
      simp only [hyf]
    unfold Ext.v333875
    rw [hinf, hfin]
    have key : finrank ℚ E * (∑ᶠ l, φ l) / finrank ℚ F ≤
        finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * v558972 l) + χ * v341924 F) / finrank ℚ F +
          χ * Real.log n) := by
      rw [div_le_iff₀ w418463]
      have h2 := mul_le_mul_of_nonneg_left hle w177687
      have h3 : finrank ℚ E * ((R.sum (fun l k => (k : ℝ) * v558972 l) + χ * v341924 F) /
          finrank ℚ F + χ * Real.log n) * finrank ℚ F = finrank ℚ E *
          (R.sum (fun l k => (k : ℝ) * v558972 l) + χ * (v341924 F + finrank ℚ F * Real.log n)) := by
        field_simp
        ring
      rw [h3]
      exact h2
    nlinarith

end w439130.w893729.v010040
