module

public import P.M16688

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w466054 (S : Finset ℕ) (v : ℝ) : 0 ≤ w511291 S v :=
  Finset.sum_nonneg fun p _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _)

theorem w001003 (S : Finset ℕ) : Continuous (w511291 S) := by
  unfold w511291
  exact continuous_finsetSum _ fun p _ => by fun_prop

theorem w310534 {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (v : ℝ) :
    w511291 S v ≤ w943886 (rexp v) := by
  have hN : rexp v < (max (S.sup id) ⌈rexp v⌉₊ : ℕ) + 1 := by
    have h1 := Nat.le_ceil (rexp v)
    have h2 : (⌈rexp v⌉₊ : ℝ) ≤ (max (S.sup id) ⌈rexp v⌉₊ : ℕ) := by
      exact_mod_cast le_max_right _ _
    linarith
  rw [w185713 hN]
  unfold w511291
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
    (fun p _ _ => mul_nonneg (Real.log_natCast_nonneg p) (le_max_right _ _))
  simp only [w943650, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨⟨(hS p hp).pos, (Finset.le_sup (f := id) hp).trans (le_max_left _ _)⟩, hS p hp⟩

theorem w492107 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ} {v : ℝ}
    (hg0 : 0 ≤ g v) (hg : g v ≤ Real.log 4 * rexp v) :
    (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' * rexp (-v) := by
  have hx0 : 0 < x := by linarith
  have w235660 : 0 < x' := by linarith
  have w257914 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  obtain ⟨_, w456038⟩ := w955394 w257914 v
  have w000881 : rexp (-v) * rexp v = 1 := by rw [← Real.exp_add]; simp
  calc (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v
      ≤ (12 * rexp (Real.log x' - v) * rexp (-v)) * (Real.log 4 * rexp v) :=
        mul_le_mul w456038 hg hg0 (by positivity)
    _ = 12 * Real.log 4 * x' * rexp (-v) := by
      rw [Real.exp_sub, Real.exp_log w235660, div_eq_mul_inv, ← Real.exp_neg]
      linear_combination (12 * Real.log 4 * x' * rexp (-v)) * w000881

theorem w304945 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') {g : ℝ → ℝ}
    (w783857 : Continuous g) (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v) :
    IntegrableOn (fun v => (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v)
      (Ioi (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have w257914 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have h1 := w558264 (Real.log x)
  have h2 := w558264 (Real.log x')
  have hcont : Continuous fun v =>
      (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v := by
    unfold w300364
    fun_prop
  have hE : IntegrableOn (fun v => 12 * Real.log 4 * x' * rexp (-v)) (Ioi (Real.log x)) := by
    have h := (exp_neg_integrableOn_Ioi (Real.log x) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  refine hE.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
  obtain ⟨w450000, _⟩ := w955394 w257914 v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg w450000 (hg0 v))]
  exact w492107 hx hxx (hg0 v) (hg v)

theorem w848142 {x x' Z : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') (w512847 : 1 ≤ Z)
    {g : ℝ → ℝ} (hg0 : ∀ v, 0 ≤ g v) (hg : ∀ v, g v ≤ Real.log 4 * rexp v)
    (w455624 : ∀ v, v ≤ Real.log Z → g v = 0) :
    ∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v ≤
      12 * Real.log 4 * x' / Z := by
  have hx0 : 0 < x := by linarith
  have w257914 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hc : 0 ≤ 12 * Real.log 4 * x' := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    have : 0 < x' := by linarith
    positivity
  obtain ⟨B, w332491⟩ : ∃ B : ℝ → ℝ,
      B = Set.indicator (Ioi (Real.log Z)) fun v => 12 * Real.log 4 * x' * rexp (-v) := ⟨_, rfl⟩
  have hBi : Integrable B := by
    rw [w332491]
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    have h := (exp_neg_integrableOn_Ioi (Real.log Z) one_pos).const_mul (12 * Real.log 4 * x')
    simp only [neg_mul, one_mul] at h
    exact h
  have hB : ∫ v, B v = 12 * Real.log 4 * x' / Z := by
    rw [w332491, integral_indicator measurableSet_Ioi, integral_const_mul, integral_exp_neg_Ioi,
      Real.exp_neg, Real.exp_log (by linarith), div_eq_mul_inv]
  have w167635 : ∀ v, (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v ≤ B v := by
    intro v
    by_cases w573381 : Real.log Z < v
    · rw [w332491, Set.indicator_of_mem (Set.mem_Ioi.2 w573381)]
      exact w492107 hx hxx (hg0 v) (hg v)
    · rw [w455624 v (not_lt.1 w573381), mul_zero, w332491, Set.indicator_of_notMem (fun h => w573381 (Set.mem_Ioi.1 h))]
  have hB0 : ∀ v, 0 ≤ B v := fun v => by
    rw [w332491]
    exact Set.indicator_nonneg (fun v _ => mul_nonneg hc (Real.exp_pos _).le) v
  calc ∫ v in Ioi (Real.log x), (w300364 (Real.log x) v - w300364 (Real.log x') v) * g v
      ≤ ∫ v in Ioi (Real.log x), B v :=
        integral_mono_of_nonneg
          (Eventually.of_forall fun v => mul_nonneg (w955394 w257914 v).1 (hg0 v))
          hBi.integrableOn (Eventually.of_forall w167635)
    _ ≤ ∫ v, B v := setIntegral_le_integral hBi (Eventually.of_forall hB0)
    _ = 12 * Real.log 4 * x' / Z := hB

end w883580
