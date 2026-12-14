module
public import P.M99787

@[expose] public section

namespace w387988

open NumberField IsDedekindDomain w351061

variable {F : Type} [Field F] [NumberField F]

private theorem w848394 {x : F} (U : Finset (HeightOneSpectrum (𝓞 F)))
    (hU : ∀ v, (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) → v ∈ U) :
    w647290 x ≤ w698540 U := by
  have hs : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1}.Finite :=
    U.finite_toSet.subset fun v w573381 => hU v w573381
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : v.valuation F x ≠ 1 ∨
      v.valuation F (x - 1) ≠ 1), Real.log (Ideal.absNorm v.asIdeal : ℝ)) =
      ∑ v ∈ hs.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    finsum_mem_eq_finite_toFinset_sum _ hs
  unfold w647290 w698540
  rw [hsum]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun v w573381 => hU v (hs.mem_toFinset.1 w573381))
    fun _ _ _ => Real.log_natCast_nonneg _

theorem w595074 {x : F} (T : Finset (HeightOneSpectrum (𝓞 F)))
    (h : ∀ v ∉ T, v.valuation F x = 1 ∧ v.valuation F (x - 1) = 1) : w647290 x ≤ w698540 T := by
  refine w848394 T fun v w573381 => ?_
  by_contra w674706
  obtain ⟨h1, h2⟩ := h v w674706
  exact w573381.elim (· h1) (· h2)

theorem w943118 {x : F} (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (w579418 : ∀ v ∉ T, v.valuation F x < 1 → v.valuation F x ≤ WithZero.exp (-(p : ℤ)))
    (w937357 : ∀ v ∉ T, 1 < v.valuation F x → WithZero.exp (r : ℤ) ≤ v.valuation F x)
    (w313712 : ∀ v ∉ T, v.valuation F (x - 1) < 1 → v.valuation F (x - 1) ≤ WithZero.exp (-(q : ℤ))) :
    w647290 x ≤ w698540 T + ht x / p + ht x / r + ht (x - 1) / q := by
  classical
  have w132172 : x - 1 ≠ 0 := sub_ne_zero.2 hx1
  set Z := (w241348 x).filter fun v => v ∉ T ∧ v.valuation F x < 1
  set P := (w241348 x).filter fun v => v ∉ T ∧ 1 < v.valuation F x
  set O := (w241348 (x - 1)).filter fun v => v ∉ T ∧ v.valuation F (x - 1) < 1
  have hsub : w647290 x ≤ w698540 (T ∪ Z ∪ P ∪ O) := by
    refine w848394 _ fun v w573381 => ?_
    by_cases w674706 : v ∈ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ w674706))
    rcases ne_or_eq (v.valuation F x) 1 with h | h
    · rcases h.lt_or_gt with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(w172054 hx0).2 h.ne, w674706, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨(w172054 hx0).2 h.ne', w674706, h⟩))
    · have w713276 : v.valuation F (x - 1) ≠ 1 := w573381.resolve_left (not_not.2 h)
      have hle : v.valuation F (x - 1) ≤ 1 :=
        (v.valuation F).map_sub_le h.le (map_one (v.valuation F)).le
      exact Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨(w172054 w132172).2 w713276, w674706, lt_of_le_of_ne hle w713276⟩)
  have w512847 : (p : ℝ) * w698540 Z ≤ ht x := w005070 hx0 Z p fun v w573381 => by
    obtain ⟨-, w674706, hlt⟩ := Finset.mem_filter.1 w573381
    exact w579418 v w674706 hlt
  have hP : (r : ℝ) * w698540 P ≤ ht x := by
    rw [← w212495]
    refine w005070 (inv_ne_zero hx0) P r fun v w573381 => ?_
    obtain ⟨-, w674706, hlt⟩ := Finset.mem_filter.1 w573381
    rw [map_inv₀, WithZero.exp_neg]
    exact inv_anti₀ WithZero.exp_pos (w937357 v w674706 hlt)
  have hO : (q : ℝ) * w698540 O ≤ ht (x - 1) := w005070 w132172 O q fun v w573381 => by
    obtain ⟨-, w674706, hlt⟩ := Finset.mem_filter.1 w573381
    exact w313712 v w674706 hlt
  have hZ' : w698540 Z ≤ ht x / p := (le_div_iff₀' (by exact_mod_cast hp)).2 w512847
  have hP' : w698540 P ≤ ht x / r := (le_div_iff₀' (by exact_mod_cast hr)).2 hP
  have w494166 : w698540 O ≤ ht (x - 1) / q := (le_div_iff₀' (by exact_mod_cast hq)).2 hO
  have h1 := w079263 (T ∪ Z ∪ P) O
  have h2 := w079263 (T ∪ Z) P
  have h3 := w079263 T Z
  linarith

end w387988
