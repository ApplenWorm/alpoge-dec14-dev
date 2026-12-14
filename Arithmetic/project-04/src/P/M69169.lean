module
public import P.M48646

@[expose] public section

namespace w387988.w875162.w044109

open Polynomial Module

namespace w571332

theorem w708291 (M : IntermediateField ℚ v864631) [FiniteDimensional ℚ M]
    (g : v864631[X]) (hg : g ≠ 0) (hc : ∀ i, g.coeff i ∈ M) (r : v864631) (hr : g.IsRoot r) :
    ∃ M' : IntermediateField ℚ v864631, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ g.natDegree * finrank ℚ M ∧ r ∈ M' := by
  obtain ⟨g', hg'⟩ : g ∈ Polynomial.lifts (algebraMap M v864631) :=
    (Polynomial.lifts_iff_coeff_lifts g).2 fun n => ⟨⟨g.coeff n, hc n⟩, rfl⟩
  have w428092 : map (algebraMap M v864631) g' = g := hg'
  have w795580 : g'.natDegree = g.natDegree := by
    rw [← w428092, natDegree_map_eq_of_injective (algebraMap M v864631).injective]
  have w568271 : g' ≠ 0 := by rintro rfl; exact hg (by simp [← w428092])
  have w432456 : aeval r g' = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, w428092]; exact hr
  have hint : IsIntegral M r := (show IsAlgebraic M r from ⟨g', w568271, w432456⟩).isIntegral
  set E := IntermediateField.adjoin M ({r} : Set v864631) with hE
  have w667136 : FiniteDimensional M E := IntermediateField.adjoin.finiteDimensional hint
  have hfin : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ M E
  refine ⟨E.restrictScalars ℚ, fun x hx => ?_, hfin, ?_, ?_⟩
  · rw [IntermediateField.mem_restrictScalars]
    exact E.algebraMap_mem ⟨x, hx⟩
  · have w559697 : Module.Free M E := Module.Free.of_divisionRing M E
    have hmul : finrank ℚ M * finrank M E = finrank ℚ E := Module.finrank_mul_finrank ℚ M E
    have hle : finrank M E ≤ g.natDegree := by
      rw [hE, IntermediateField.adjoin.finrank hint, ← w795580]
      exact natDegree_le_of_dvd (minpoly.dvd M r w432456) w568271
    calc finrank ℚ (E.restrictScalars ℚ) = finrank ℚ E := rfl
      _ = finrank ℚ M * finrank M E := hmul.symm
      _ ≤ g.natDegree * finrank ℚ M := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hle
  · exact IntermediateField.mem_adjoin_simple_self M r

theorem w061626 (n : ℕ) : ∀ (M : IntermediateField ℚ v864631) [FiniteDimensional ℚ M]
    (f : v864631[X]), f ≠ 0 → f.natDegree ≤ n → (∀ i, f.coeff i ∈ M) →
    ∃ M' : IntermediateField ℚ v864631, M ≤ M' ∧ FiniteDimensional ℚ M' ∧
      finrank ℚ M' ≤ n.factorial * finrank ℚ M ∧ ∀ r, f.IsRoot r → r ∈ M' := by
  induction n with
  | zero =>
    intro M _ f hf hn _
    refine ⟨M, le_rfl, inferInstance, by simp, fun r hr => ?_⟩
    rw [eq_C_of_natDegree_eq_zero (Nat.le_zero.1 hn)] at hr hf
    exact absurd (by simpa using hr) (by simpa using hf)
  | succ n ih =>
    intro M _ f hf hn hc
    by_cases w432456 : ∃ r, f.IsRoot r
    · obtain ⟨r, hr⟩ := w432456
      obtain ⟨M₁, hM₁, w554964, w429525, hr₁⟩ := w708291 M f hf hc r hr
      set q := f /ₘ (X - C r) with hq
      have hfq : (X - C r) * q = f := mul_divByMonic_eq_iff_isRoot.2 hr
      have w190203 : q ≠ 0 := by rintro h; rw [h, mul_zero] at hfq; exact hf hfq.symm
      have w577688 : q.natDegree ≤ n := by
        rw [hq, natDegree_divByMonic _ (monic_X_sub_C r), natDegree_X_sub_C]; omega
      have hqc : ∀ i, q.coeff i ∈ M₁ := fun i => by
        rw [hq, coeff_divByMonic_X_sub_C]
        exact sum_mem fun j _ => mul_mem (pow_mem hr₁ _) (hM₁ (hc j))
      obtain ⟨M₂, hM₂, w700341, w497355, w410619⟩ := ih M₁ q w190203 w577688 hqc
      refine ⟨M₂, hM₁.trans hM₂, w700341, ?_, fun s hs => ?_⟩
      · calc finrank ℚ M₂ ≤ n.factorial * finrank ℚ M₁ := w497355
          _ ≤ n.factorial * ((n + 1) * finrank ℚ M) :=
            Nat.mul_le_mul_left _ (w429525.trans (Nat.mul_le_mul_right _ hn))
          _ = (n + 1).factorial * finrank ℚ M := by rw [Nat.factorial_succ]; ring
      · rw [← hfq, IsRoot, eval_mul, mul_eq_zero, eval_sub, eval_X, eval_C, sub_eq_zero] at hs
        rcases hs with rfl | hs
        · exact hM₂ hr₁
        · exact w410619 s hs
    · push Not at w432456
      exact ⟨M, le_rfl, inferInstance,
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos _), fun r hr => absurd hr (w432456 r)⟩

end w571332

open w571332 in
theorem w759845 : w571332 := by
  intro K δ f _ hδ hf w795580 hc
  have hg : (X ^ 12 - C (δ ^ 12) : v864631[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) _
  have w783857 : ∀ i, (X ^ 12 - C (δ ^ 12) : v864631[X]).coeff i ∈ K := fun i => by
    rw [coeff_sub, coeff_X_pow, coeff_C]
    split_ifs <;> simp [hδ, sub_mem, one_mem, zero_mem]
  have hgr : (X ^ 12 - C (δ ^ 12) : v864631[X]).IsRoot δ := by simp
  obtain ⟨K₁, hK₁, w554964, w429525, hδ₁⟩ := w708291 K _ hg w783857 δ hgr
  rw [natDegree_X_pow_sub_C] at w429525
  obtain ⟨L, hL, w457275, w244574, hroots⟩ := w061626 3 K₁ f hf w795580 fun i => hK₁ (hc i)
  refine ⟨L, hK₁.trans hL, w457275, ?_, hL hδ₁, hroots⟩
  calc finrank ℚ L ≤ Nat.factorial 3 * finrank ℚ K₁ := w244574
    _ ≤ 6 * (12 * finrank ℚ K) := Nat.mul_le_mul (by decide) w429525
    _ = 72 * finrank ℚ K := by ring

end w387988.w875162.w044109
