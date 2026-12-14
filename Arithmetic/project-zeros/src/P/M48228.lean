import Mathlib

namespace v648205.w838313.v821188

open Complex MeasureTheory

private lemma w253473 : Summable fun m : ℤ ↦ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.mpr one_lt_two) ?_
  filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with m hm
  have hm0 : m ≠ 0 := by simpa using hm
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
  have hpos : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_div]
  apply inv_anti₀ hpos
  nlinarith [sq_abs (m : ℝ), abs_nonneg (m : ℝ)]

private lemma w289539 {ι : Type*} [Fintype ι] (g : ℤ → ℝ) (hg0 : ∀ m, 0 ≤ g m)
    (hg : Summable g) : Summable fun k : ι → ℤ ↦ ∏ i, g (k i) := by
  classical
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' m, g m)
    (fun k ↦ Finset.prod_nonneg fun i _ ↦ hg0 _) ?_
  intro u
  calc ∑ k ∈ u, ∏ i, g (k i)
      ≤ ∑ k ∈ Fintype.piFinset (fun i : ι ↦ u.image (fun k ↦ k i)), ∏ i, g (k i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro k hk
          rw [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem _ hk
        · intro k _ _
          exact Finset.prod_nonneg fun i _ ↦ hg0 _
    _ = ∏ i : ι, ∑ m ∈ u.image (fun k ↦ k i), g m :=
        by rw [Finset.prod_univ_sum]
    _ ≤ ∏ _i : ι, ∑' m, g m := by
        apply Finset.prod_le_prod₀
        · intro i _
          exact Finset.sum_nonneg fun m _ ↦ hg0 m
        · intro i _
          exact hg.sum_le_tsum _ (fun m _ ↦ hg0 m)

private lemma w790606 (R : ℝ) (hR : 0 ≤ R) (x : ℝ) (hx : |x| ≤ R) (m : ℤ) :
    ((1 + |x + m|) ^ 2)⁻¹ ≤ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹ := by
  have h1 : |(m : ℝ)| ≤ |x + m| + |x| := by
    have := abs_add_le (x + m) (-x)
    rw [abs_neg] at this
    simpa using this
  have h2 : 1 + |(m : ℝ)| ≤ (1 + R) * (1 + |x + m|) := by
    nlinarith [abs_nonneg (x + m)]
  have h3 := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ 1 + |(m : ℝ)|) h2
  rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [h3]

private lemma w694465 {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (C : ℝ)
    (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) (R : ℝ) (hR : 0 ≤ R)
    (t : ι → ℝ) (ht : ∀ i, |t i| ≤ R) (k : ι → ℤ) :
    ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
  have hp : 0 ≤ ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
    Finset.prod_nonneg fun i _ ↦ by positivity
  calc ‖F (t + fun i ↦ (k i : ℝ))‖ ≤ C * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ := hC _
    _ ≤ max C 0 * ∏ i, ((1 + |(t + fun i ↦ (k i : ℝ)) i|) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hp
    _ ≤ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        apply Finset.prod_le_prod₀
        · intro i _
          positivity
        · intro i _
          simp only [Pi.add_apply]
          exact w790606 R hR (t i) (ht i) (k i)

private lemma w218265 {ι : Type*} [Fintype ι] (C R : ℝ) :
    Summable fun k : ι → ℤ ↦ max C 0 * ∏ i, ((1 + R) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
  (w289539 (fun m : ℤ ↦ (1 + R) ^ 2 * ((1 + |(m : ℝ)|) ^ 2)⁻¹)
    (fun m ↦ by positivity) (w253473.mul_left _)).mul_left _

private lemma w178066 {ι : Type*} [Fintype ι] (t₀ t : ι → ℝ)
    (ht : t ∈ Metric.ball t₀ 1) (i : ι) : |t i| ≤ ∑ j, |t₀ j| + 1 := by
  have h1 : |t i - t₀ i| < 1 := by
    have := norm_le_pi_norm (t - t₀) i
    rw [Metric.mem_ball, dist_eq_norm] at ht
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    linarith
  have h2 : |t₀ i| ≤ ∑ j, |t₀ j| :=
    Finset.single_le_sum (f := fun j ↦ |t₀ j|) (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have h3 : |t i| ≤ |t i - t₀ i| + |t₀ i| := by
    have := abs_add_le (t i - t₀ i) (t₀ i)
    simpa using this
  linarith

theorem w435314 {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℂ) (hF : Continuous F)
    (C : ℝ) (hC : ∀ t, ‖F t‖ ≤ C * ∏ i, ((1 + |t i|) ^ 2)⁻¹) :
    (∀ t : ι → ℝ, Summable fun k : ι → ℤ ↦ ‖F (t + fun i ↦ (k i : ℝ))‖) ∧
    ∃ P : C(UnitAddTorus ι, ℂ), ∀ t : ι → ℝ,
      P (fun i ↦ (t i : UnitAddCircle)) = ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) := by
  classical
  set Q : (ι → ℝ) → ℂ := fun t ↦ ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ)) with hQ
  have hbound : ∀ t₀ : ι → ℝ, ∀ t ∈ Metric.ball t₀ 1, ∀ k : ι → ℤ,
      ‖F (t + fun i ↦ (k i : ℝ))‖ ≤
        max C 0 * ∏ i, ((1 + (∑ j, |t₀ j| + 1)) ^ 2 * ((1 + |(k i : ℝ)|) ^ 2)⁻¹) :=
    fun t₀ t ht k ↦ w694465 F C hC _ (by positivity) t (w178066 t₀ t ht) k
  have hsum : ∀ t : ι → ℝ, Summable fun k : ι → ℤ ↦ ‖F (t + fun i ↦ (k i : ℝ))‖ := fun t ↦
    Summable.of_nonneg_of_le (fun k ↦ norm_nonneg _) (hbound t t (Metric.mem_ball_self one_pos))
      (w218265 C _)
  have hcont : Continuous Q := by
    rw [continuous_iff_continuousAt]
    intro t₀
    have hon : ContinuousOn Q (Metric.ball t₀ 1) :=
      continuousOn_tsum (fun k ↦ (hF.comp (continuous_id.add continuous_const)).continuousOn)
        (w218265 C _) (fun k t ht ↦ hbound t₀ t ht k)
    exact hon.continuousAt (Metric.ball_mem_nhds t₀ one_pos)
  have hper : ∀ t : ι → ℝ, ∀ m : ι → ℤ, Q (t + fun i ↦ (m i : ℝ)) = Q t := by
    intro t m
    show ∑' k : ι → ℤ, F ((t + fun i ↦ (m i : ℝ)) + fun i ↦ (k i : ℝ)) =
      ∑' k : ι → ℤ, F (t + fun i ↦ (k i : ℝ))
    rw [← (Equiv.addLeft m).tsum_eq (fun k : ι → ℤ ↦ F (t + fun i ↦ (k i : ℝ)))]
    refine tsum_congr fun k ↦ congrArg F ?_
    ext i
    simp [add_assoc]
  let π : C(ι → ℝ, UnitAddTorus ι) :=
    ⟨fun t i ↦ (t i : UnitAddCircle), continuous_pi fun i ↦
      continuous_quotient_mk'.comp (continuous_apply i)⟩
  have hπ : Topology.IsQuotientMap π :=
    (IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk).isQuotientMap
  have hfac : Function.FactorsThrough (⟨Q, hcont⟩ : C(ι → ℝ, ℂ)) π := by
    intro a b hab
    have hm : ∀ i, ∃ n : ℤ, b i = a i + n := by
      intro i
      have h := congrFun hab i
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
      exact ⟨n, by simp at hn; linarith⟩
    choose m hm using hm
    have hb : b = a + fun i ↦ (m i : ℝ) := by
      ext i
      simp [hm i]
    show Q a = Q b
    rw [hb, hper]
  refine ⟨hsum, hπ.lift ⟨Q, hcont⟩ hfac, fun t ↦ ?_⟩
  exact DFunLike.congr_fun (hπ.lift_comp ⟨Q, hcont⟩ hfac) t

end v648205.w838313.v821188
