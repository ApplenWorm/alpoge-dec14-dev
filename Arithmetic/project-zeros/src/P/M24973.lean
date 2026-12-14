module

public import P.M05692
public import P.M16279

@[expose] public section

namespace w920300.w637037

open Complex MeasureTheory Filter Topology

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem w633114 {T : ℝ} (hT : 0 < T) {F : ℝ → ℝ} (hm : Measurable F)
    (hbv : BoundedVariationOn F (Set.Icc 0 T)) (a1 a2 : ℝ) :
    ∃ C : ℝ, ∀ a t : ℝ, a1 ≤ a → a ≤ a2 → ‖w293982 T F (a + t * I)‖ ≤ C / (1 + |t|) := by
  set V := (eVariationOn F (Set.Icc 0 T)).toReal with hV
  set w572068 := |F 0| + V with w526944
  set A := |a1| + |a2| with hA
  set E := Real.exp (A * T) with w730890
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have w269173 : 0 ≤ w572068 := by positivity
  have hE : 0 < E := Real.exp_pos _
  have w700477 : ∀ x ∈ Set.Icc 0 T, |F x| ≤ w572068 := by
    intro x hx
    have e := eVariationOn.edist_le F hx (⟨le_rfl, hT.le⟩ : (0 : ℝ) ∈ Set.Icc 0 T)
    rw [edist_dist] at e
    have e' : dist (F x) (F 0) ≤ V := (ENNReal.ofReal_le_iff_le_toReal hbv).1 e
    rw [Real.dist_eq] at e'
    have := abs_sub_abs_le_abs_sub (F x) (F 0)
    linarith
  have w354342 : ∀ a, a1 ≤ a → a ≤ a2 → ∀ u ∈ Set.Icc 0 T, Real.exp (a * u) ≤ E := by
    intro a w350689 w158765 u hu
    refine Real.exp_le_exp.2 ?_
    have w772803 : |a| ≤ A := by
      rcases abs_cases a with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        linarith [le_abs_self a2, neg_abs_le a1, abs_nonneg a1, abs_nonneg a2]
    have h1 : a * u ≤ |a| * u := mul_le_mul_of_nonneg_right (le_abs_self a) hu.1
    have h2 : |a| * u ≤ A * T := mul_le_mul w772803 hu.2 hu.1 (by positivity)
    linarith
  set K1 := w572068 * E + E * V + E * (w572068 * E) with w501682
  have hK1 : 0 ≤ K1 := by positivity
  set C0 := w572068 * E * T with w960832
  have w819175 : 0 ≤ C0 := by positivity
  set t0 := 1 + Real.pi / T with w846707
  refine ⟨max (C0 * (1 + t0)) (2 * (Real.pi * K1)), fun a t w350689 w158765 => ?_⟩
  set w085608 : ℝ → ℂ := fun u => (F u : ℂ) * cexp ((a + t * I) * u) with w029106
  have hL : w293982 T F (a + t * I) = ∫ u in (0 : ℝ)..T, w085608 u := rfl
  have hnorm : ∀ x v : ℝ, ‖(x : ℂ) * cexp ((a + t * I) * v)‖ = |x| * Real.exp (a * v) := by
    intro x v
    simp [Complex.norm_exp]
  have w055743 : ∀ u ∈ Set.Icc 0 T, ‖w085608 u‖ ≤ w572068 * E := fun u hu => by
    rw [w029106, hnorm]
    exact mul_le_mul (w700477 u hu) (w354342 a w350689 w158765 u hu) (Real.exp_pos _).le w269173
  have hpos : 0 < 1 + |t| := by positivity
  rw [hL]
  by_cases ht : |t| ≤ t0
  · have h1 : ‖∫ u in (0 : ℝ)..T, w085608 u‖ ≤ w572068 * E * |T - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => by
        rw [Set.uIoc_of_le hT.le] at hu
        exact w055743 u (Set.Ioc_subset_Icc_self hu)
    rw [sub_zero, abs_of_pos hT] at h1
    calc ‖∫ u in (0 : ℝ)..T, w085608 u‖ ≤ C0 := h1
      _ ≤ C0 * (1 + t0) / (1 + |t|) := by
        rw [le_div_iff₀ hpos]
        exact mul_le_mul_of_nonneg_left (by linarith) w819175
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_left _ _
  · push_neg at ht
    have w038255 : 1 < |t| := by
      have : 0 < Real.pi / T := div_pos Real.pi_pos hT
      linarith
    have w217079 : 0 < |t| := by linarith
    obtain ⟨h, w730680⟩ : ∃ h : ℝ, h = Real.pi / |t| := ⟨_, rfl⟩
    have hh : 0 < h := by rw [w730680]; exact div_pos Real.pi_pos w217079
    have w646872 : h ≤ T := by
      rw [w730680, div_le_iff₀ w217079]
      have : Real.pi / T < |t| := by linarith
      rw [div_lt_iff₀ hT] at this
      linarith
    have w125360 : t * h = Real.pi ∨ t * h = -Real.pi := by
      rcases le_or_gt 0 t with h0 | h0
      · left
        have w918091 : 0 < t := by rwa [abs_of_nonneg h0] at w217079
        rw [w730680, abs_of_pos w918091, mul_div_assoc', div_eq_iff w918091.ne']
        ring
      · right
        rw [w730680, abs_of_neg h0, mul_div_assoc', div_eq_iff (by linarith)]
        ring
    have hm1 : cexp (-((t : ℂ) * (h : ℂ)) * I) = -1 := by
      have hc : (t : ℂ) * (h : ℂ) = ((t * h : ℝ) : ℂ) := by push_cast; ring
      rcases w125360 with e | e <;> rw [hc, e] <;> simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    set c : ℂ := cexp ((a : ℂ) * (h : ℂ)) with w839225
    have w652731 : c = ((Real.exp (a * h) : ℝ) : ℂ) := by rw [Complex.ofReal_exp, Complex.ofReal_mul]
    have key : ∀ v : ℝ, w085608 v + c * w085608 (v - h) = ((F v : ℂ) - F (v - h)) * cexp ((a + t * I) * v) := by
      intro v
      have e : c * cexp ((a + t * I) * ((v - h : ℝ) : ℂ)) = -cexp ((a + t * I) * v) := by
        rw [w839225, ← Complex.exp_add,
          show (a : ℂ) * h + (a + t * I) * ((v - h : ℝ) : ℂ) = (a + t * I) * v + (-((t : ℂ) * h) * I) by
            push_cast; ring, Complex.exp_add, hm1, mul_neg_one]
      simp only [w029106]
      linear_combination (F (v - h) : ℂ) * e
    have w137825 : AEStronglyMeasurable w085608 volume := by
      rw [w029106]
      fun_prop
    have w648101 : IntervalIntegrable w085608 volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      exact Measure.integrableOn_of_bounded (M := w572068 * E) measure_Icc_lt_top.ne w137825
        ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall w055743))
    have w774279 : IntervalIntegrable (fun v => w085608 (v - h)) volume h (T + h) := by
      have := w648101.comp_sub_right h
      rwa [zero_add] at this
    have w916482 : IntervalIntegrable w085608 volume 0 h := w648101.mono_set (by
      rw [Set.uIcc_of_le hh.le, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc le_rfl w646872)
    have w874496 : IntervalIntegrable w085608 volume h T := w648101.mono_set (by
      rw [Set.uIcc_of_le w646872, Set.uIcc_of_le hT.le]; exact Set.Icc_subset_Icc hh.le le_rfl)
    have w102945 : IntervalIntegrable (fun v => w085608 (v - h)) volume h T := w774279.mono_set (by
      rw [Set.uIcc_of_le w646872, Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc le_rfl (by linarith))
    have w375763 : IntervalIntegrable (fun v => w085608 (v - h)) volume T (T + h) := w774279.mono_set (by
      rw [Set.uIcc_of_le (by linarith : T ≤ T + h), Set.uIcc_of_le (by linarith : h ≤ T + h)]
      exact Set.Icc_subset_Icc w646872 le_rfl)
    have e1 := intervalIntegral.integral_add_adjacent_intervals w916482 w874496
    have e2 := intervalIntegral.integral_add_adjacent_intervals w102945 w375763
    have hshift : ∫ v in h..(T + h), w085608 (v - h) = ∫ u in (0 : ℝ)..T, w085608 u := by
      simp only [intervalIntegral.integral_comp_sub_right, sub_self, add_sub_cancel_right]
    have w694113 : ∫ v in h..T, (w085608 v + c * w085608 (v - h)) =
        (∫ v in h..T, w085608 v) + c * ∫ v in h..T, w085608 (v - h) := by
      rw [intervalIntegral.integral_add w874496 (w102945.const_mul c), intervalIntegral.integral_const_mul]
    have w759487 : (1 + c) * ∫ u in (0 : ℝ)..T, w085608 u = (∫ u in (0 : ℝ)..h, w085608 u) +
        (∫ v in h..T, (w085608 v + c * w085608 (v - h))) + c * ∫ v in T..(T + h), w085608 (v - h) := by
      linear_combination (-1 : ℂ) * e1 - w694113 - c * e2 - c * hshift
    have w858668 : ‖∫ u in (0 : ℝ)..h, w085608 u‖ ≤ w572068 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := h) (C := w572068 * E)
        (f := w085608) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          exact w055743 u ⟨hu.1.le, hu.2.trans w646872⟩
      rwa [sub_zero, abs_of_pos hh] at this
    have w826752 : ‖∫ v in T..(T + h), w085608 (v - h)‖ ≤ w572068 * E * h := by
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := T) (b := T + h) (C := w572068 * E)
        (f := fun v => w085608 (v - h)) fun u hu => by
          rw [Set.uIoc_of_le (by linarith : T ≤ T + h)] at hu
          exact w055743 (u - h) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [add_sub_cancel_left, abs_of_pos hh] at this
    have w387077 : IntervalIntegrable (fun v => |F v - F (v - h)| * E) volume h T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le w646872]
      refine Measure.integrableOn_of_bounded (M := 2 * w572068 * E) measure_Icc_lt_top.ne
        (by fun_prop) ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall ?_))
      intro v w573381
      have w747348 := abs_le.1 (w700477 v ⟨by linarith [w573381.1], w573381.2⟩)
      have w583709 := abs_le.1 (w700477 (v - h) ⟨by linarith [w573381.1], by linarith [w573381.2]⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : |F v - F (v - h)| ≤ 2 * w572068 := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith
    have bM : ‖∫ v in h..T, (w085608 v + c * w085608 (v - h))‖ ≤ E * (h * V) := by
      calc ‖∫ v in h..T, (w085608 v + c * w085608 (v - h))‖ ≤ ∫ v in h..T, ‖w085608 v + c * w085608 (v - h)‖ :=
            intervalIntegral.norm_integral_le_integral_norm w646872
        _ ≤ ∫ v in h..T, |F v - F (v - h)| * E := by
            refine intervalIntegral.integral_mono_on w646872 (w874496.add (w102945.const_mul c)).norm w387077 ?_
            intro v w573381
            rw [key, show ((F v : ℂ) - F (v - h)) = ((F v - F (v - h) : ℝ) : ℂ) by push_cast; ring,
              hnorm]
            exact mul_le_mul_of_nonneg_left (w354342 a w350689 w158765 v ⟨by linarith [w573381.1], w573381.2⟩)
              (abs_nonneg _)
        _ = (∫ v in h..T, |F v - F (v - h)|) * E := intervalIntegral.integral_mul_const _ _
        _ ≤ (h * V) * E := by
            gcongr
            exact w920300.w729289.w706139 hh w646872 hm hbv
        _ = E * (h * V) := by ring
    have w621878 : ‖c‖ ≤ E := by
      rw [w652731, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact w354342 a w350689 w158765 h ⟨hh.le, w646872⟩
    have w932243 : 1 ≤ ‖1 + c‖ := by
      rw [w652731, show (1 : ℂ) + ((Real.exp (a * h) : ℝ) : ℂ) = ((1 + Real.exp (a * h) : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith [Real.exp_pos (a * h)]
    have w137697 : ‖∫ u in (0 : ℝ)..T, w085608 u‖ ≤ h * K1 := by
      have hS := mul_le_mul w621878 w826752 (norm_nonneg _) hE.le
      calc ‖∫ u in (0 : ℝ)..T, w085608 u‖ ≤ ‖1 + c‖ * ‖∫ u in (0 : ℝ)..T, w085608 u‖ :=
            le_mul_of_one_le_left (norm_nonneg _) w932243
        _ = ‖(1 + c) * ∫ u in (0 : ℝ)..T, w085608 u‖ := (norm_mul _ _).symm
        _ ≤ ‖∫ u in (0 : ℝ)..h, w085608 u‖ + ‖∫ v in h..T, (w085608 v + c * w085608 (v - h))‖ +
              ‖c‖ * ‖∫ v in T..(T + h), w085608 (v - h)‖ := by
            rw [w759487, ← norm_mul]
            exact norm_add₃_le
        _ ≤ w572068 * E * h + E * (h * V) + E * (w572068 * E * h) := by gcongr
        _ = h * K1 := by rw [w501682]; ring
    have hK : 0 ≤ Real.pi * K1 := mul_nonneg Real.pi_pos.le hK1
    calc ‖∫ u in (0 : ℝ)..T, w085608 u‖ ≤ h * K1 := w137697
      _ ≤ 2 * (Real.pi * K1) / (1 + |t|) := by
        rw [w730680, div_mul_eq_mul_div, div_le_div_iff₀ w217079 hpos]
        nlinarith [mul_nonneg hK (by linarith : (0 : ℝ) ≤ |t| - 1)]
      _ ≤ max (C0 * (1 + t0)) (2 * (Real.pi * K1)) / (1 + |t|) := by
        gcongr
        exact le_max_right _ _

end w920300.w637037
