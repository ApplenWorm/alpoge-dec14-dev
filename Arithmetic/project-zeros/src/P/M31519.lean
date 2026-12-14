module

public import P.M82095
public import P.M47649
public import Mathlib.Analysis.MellinInversion

@[expose] public section

namespace w920300

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

private theorem w023889 {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => ((max (a - t) 0 : ℝ) : ℂ)) s ((a : ℂ) ^ (s + 1) / (s * (s + 1))) := by
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h1 : -1 < (s - 1).re := by simp; linarith
  have h2 : -1 < s.re := by linarith
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  let F : ℝ → ℂ := fun t => (a : ℂ) * (t : ℂ) ^ (s - 1) - (t : ℂ) ^ s
  have w214820 : Set.EqOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((max (a - t) 0 : ℝ) : ℂ))
      ((Set.Ioc 0 a).indicator F) (Set.Ioi 0) := by
    intro t ht
    simp only [Set.mem_Ioi] at ht
    beta_reduce
    by_cases w630299 : t ≤ a
    · rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 a from ⟨ht, w630299⟩), max_eq_left (by linarith)]
      have hp : (t : ℂ) ^ s = (t : ℂ) ^ (s - 1) * t := by
        conv_lhs => rw [← sub_add_cancel s 1]
        rw [cpow_add _ _ (ofReal_ne_zero.2 ht.ne'), cpow_one]
      simp only [F, smul_eq_mul, hp]
      push_cast
      ring
    · rw [Set.indicator_of_notMem (fun h => w630299 h.2), max_eq_right (by linarith)]
      simp
  have hint : IntegrableOn F (Set.Ioc 0 a) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
    exact ((intervalIntegral.intervalIntegrable_cpow' h1).const_mul _).sub
      (intervalIntegral.intervalIntegrable_cpow' h2)
  have w107972 : ∫ t in Set.Ioc 0 a, F t = (a : ℂ) ^ (s + 1) / (s * (s + 1)) := by
    rw [← intervalIntegral.integral_of_le ha.le]
    simp only [F]
    rw [intervalIntegral.integral_sub ((intervalIntegral.intervalIntegrable_cpow' h1).const_mul _)
      (intervalIntegral.intervalIntegrable_cpow' h2), intervalIntegral.integral_const_mul,
      integral_cpow (Or.inl h1), integral_cpow (Or.inl h2), sub_add_cancel]
    simp only [ofReal_zero, zero_cpow hs0, zero_cpow hs1, sub_zero]
    rw [cpow_add _ _ ha0, cpow_one]
    field_simp
    ring
  have hind : IntegrableOn ((Set.Ioc 0 a).indicator F) (Set.Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioc).2 hint).integrableOn
  refine ⟨?_, ?_⟩
  · exact hind.congr_fun w214820.symm measurableSet_Ioi
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi w214820, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self, w107972]

private theorem w574089 {ξ h : ℝ} (hh : 0 < h) (x : ℝ) :
    w970857 ξ h x = (max (ξ + h - x) 0 - max (ξ - x) 0) / h := by
  unfold w970857
  rcases le_or_gt x ξ with hx | hx
  · have h1 : 1 ≤ (ξ + h - x) / h := by rw [le_div_iff₀ hh]; linarith
    rw [min_eq_left h1, max_eq_right zero_le_one, max_eq_left (by linarith), max_eq_left (by linarith)]
    field_simp
    ring
  rcases le_or_gt x (ξ + h) with hx' | hx'
  · have h1 : (ξ + h - x) / h ≤ 1 := by rw [div_le_one hh]; linarith
    have h0 : 0 ≤ (ξ + h - x) / h := div_nonneg (by linarith) hh.le
    rw [min_eq_right h1, max_eq_right h0, max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
  · have hn : (ξ + h - x) / h < 0 := div_neg_of_neg_of_pos (by linarith) hh
    rw [min_eq_right (by linarith), max_eq_left hn.le, max_eq_right (by linarith),
      max_eq_right (by linarith)]
    simp

private theorem w141016 (ξ h : ℝ) : Continuous (w970857 ξ h) := by
  unfold w970857
  fun_prop

private theorem w594960 {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => (w970857 ξ h t : ℂ)) s (w519685 ξ h s) := by
  have hA := w023889 (by linarith : 0 < ξ + h) hs
  have hB := w023889 hξ hs
  have hD := hasMellin_const_smul (hasMellin_sub hA.1 hB.1).1 ((h : ℂ)⁻¹)
  have hf : (fun t : ℝ => (w970857 ξ h t : ℂ)) =
      fun t => (h : ℂ)⁻¹ • (((max (ξ + h - t) 0 : ℝ) : ℂ) - ((max (ξ - t) 0 : ℝ) : ℂ)) := by
    funext t
    rw [w574089 hh t, smul_eq_mul]
    push_cast
    ring
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; simp at this; linarith
  have w767044 : (h : ℂ) ≠ 0 := ofReal_ne_zero.2 hh.ne'
  rw [hf]
  refine ⟨hD.1, ?_⟩
  rw [hD.2, (hasMellin_sub hA.1 hB.1).2, hA.2, hB.2, smul_eq_mul]
  unfold w519685
  field_simp

theorem w975106 {ξ h c x : ℝ} (hξ : 0 < ξ) (hh : 0 < h) (hc : 0 < c) (hx : 0 < x) :
    1 / (2 * Real.pi) * ∫ t : ℝ, w519685 ξ h (c + t * I) * (x : ℂ) ^ (-(c + t * I)) =
      (w970857 ξ h x : ℂ) := by
  have w795422 : ∀ y : ℝ, 0 < ((c : ℂ) + y * I).re := fun y => by simp [hc]
  have hm : ∀ y : ℝ, mellin (fun t : ℝ => (w970857 ξ h t : ℂ)) (c + y * I) = w519685 ξ h (c + y * I) :=
    fun y => (w594960 hξ hh (w795422 y)).2
  have hconv : MellinConvergent (fun t : ℝ => (w970857 ξ h t : ℂ)) c :=
    (w594960 hξ hh (s := c) (by simp [hc])).1
  have hcont : Continuous fun y : ℝ => w519685 ξ h (c + y * I) :=
    continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := w519685 ξ h) (f := fun y : ℝ => (c : ℂ) + y * I) (x := y)
        (w192789 hξ hh (w795422 y)).continuousAt (by fun_prop)
  have w363338 : VerticalIntegrable (mellin (fun t : ℝ => (w970857 ξ h t : ℂ))) c := by
    unfold VerticalIntegrable
    simp only [hm]
    set m : ℝ := min (c ^ 2) 1 with w358442
    have hm0 : 0 < m := lt_min (by positivity) one_pos
    set K : ℝ := 2 * (ξ + h) ^ (c + 1) / (h * m) with hK
    refine (integrable_inv_one_add_sq.const_mul K).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    have hb := w212926 hξ hh (w795422 y)
    have hr : ((c : ℂ) + y * I).re = c := by simp
    rw [hr] at hb
    have hn1 : ‖(c : ℂ) + y * I‖ = √(c ^ 2 + y ^ 2) := by
      rw [Complex.norm_add_mul_I]
    have hn2 : ‖(c : ℂ) + y * I + 1‖ = √((c + 1) ^ 2 + y ^ 2) := by
      rw [show (c : ℂ) + y * I + 1 = ((c + 1 : ℝ) : ℂ) + y * I by push_cast; ring, Complex.norm_add_mul_I]
    have hle : √(c ^ 2 + y ^ 2) ≤ √((c + 1) ^ 2 + y ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have hsq : √(c ^ 2 + y ^ 2) * √(c ^ 2 + y ^ 2) = c ^ 2 + y ^ 2 := Real.mul_self_sqrt (by positivity)
    have hP : m * (1 + y ^ 2) ≤ ‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖ := by
      rw [hn1, hn2]
      have h1 : m ≤ c ^ 2 := min_le_left _ _
      have h2 : m ≤ 1 := min_le_right _ _
      have h3 : √(c ^ 2 + y ^ 2) * √(c ^ 2 + y ^ 2) ≤ √(c ^ 2 + y ^ 2) * √((c + 1) ^ 2 + y ^ 2) :=
        mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg y]
    have hpos : 0 < h * (m * (1 + y ^ 2)) := by positivity
    have hnum : 0 ≤ 2 * (ξ + h) ^ (c + 1) := by
      have : 0 < ξ + h := by linarith
      positivity
    calc ‖w519685 ξ h (c + y * I)‖
        ≤ 2 * (ξ + h) ^ (c + 1) / (h * ‖(c : ℂ) + y * I‖ * ‖(c : ℂ) + y * I + 1‖) := hb
      _ ≤ 2 * (ξ + h) ^ (c + 1) / (h * (m * (1 + y ^ 2))) := by
        rw [mul_assoc]
        exact div_le_div_of_nonneg_left hnum hpos (mul_le_mul_of_nonneg_left hP hh.le)
      _ = K * (1 + y ^ 2)⁻¹ := by rw [hK]; field_simp
  have key := mellinInv_mellin_eq c (fun t : ℝ => (w970857 ξ h t : ℂ)) hx hconv w363338
    ((continuous_ofReal.comp (w141016 ξ h)).continuousAt)
  unfold mellinInv at key
  simp only [hm] at key
  rw [← key, Complex.real_smul]
  push_cast
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul]
  ring

end w920300
