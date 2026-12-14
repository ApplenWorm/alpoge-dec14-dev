module

public import P.M04353

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

theorem w165507 {t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ v in Ioi t, w162592 T v * (v + w254366 v) =
      w630800 T + 4 * T + ∫ u in Ioi (0 : ℝ), w162592 0 u * u := by
  have w404670 : 0 ≤ T := ht.trans hT
  have hD := w303861
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Set.Ioi_subset_Ioi hT)
    (fun v w573381 => by simp [w789861 (not_lt.1 w573381.2)])]
  have hs := w384235
    (fun u => w162592 T (u + T) * ((u + T) + w254366 (u + T))) T
  simp only [sub_add_cancel] at hs
  rw [← hs]
  have w167635 : ∀ u ∈ Ioi (0 : ℝ), w162592 T (u + T) * ((u + T) + w254366 (u + T)) =
      w162592 0 u * w254366 (T + u) + T * w162592 0 u +
        w162592 0 u * u := by
    intro u _
    rw [w714665, add_comm u T]
    ring
  have w826361 : ∀ u, 0 ≤ u → |w254366 (T + u)| ≤ T + 1 * u := by
    intro u hu
    have h := w147915 (T + u)
    have h2 : |T + u| = T + u := abs_of_nonneg (by linarith)
    rw [h2] at h
    linarith
  have w674330 : IntegrableOn (fun u => w162592 0 u * w254366 (T + u)) (Ioi 0) :=
    w072564 0 le_rfl (by fun_prop) w826361
  have w399631 : IntegrableOn (fun u => w162592 0 u * 1) (Ioi 0) :=
    w072564 0 le_rfl (f := fun _ => (1 : ℝ)) continuous_const
      (A := 1) (B := 0) (fun (u : ℝ) (_ : (0 : ℝ) ≤ u) => by simp)
  have w514551 : IntegrableOn (fun u => w162592 0 u * u) (Ioi 0) :=
    w072564 0 le_rfl (f := fun u => u) continuous_id'
      (A := 0) (B := 1) (fun (u : ℝ) (hu : (0 : ℝ) ≤ u) => by rw [abs_of_nonneg hu]; linarith)
  have w854862 : IntegrableOn (fun u => T * w162592 0 u) (Ioi 0) := by
    have h := w399631.const_mul T
    simp only [mul_one] at h
    exact h
  rw [setIntegral_congr_fun measurableSet_Ioi w167635, integral_add
    (f := fun u => w162592 0 u * w254366 (T + u) + T * w162592 0 u)
    (w674330.add w854862) w514551,
    integral_add w674330 w854862, integral_const_mul, w587679]
  have hS : ∫ u in Ioi (0 : ℝ), w162592 0 u * w254366 (T + u) =
      w630800 T := by
    unfold w630800 w197371
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    rw [w453012 (le_of_lt hu)]
  rw [hS]
  ring

theorem w265916 {x x' : ℝ} (hx : 1 ≤ x) (hxx : x ≤ x') :
    ∫ v in Ioi (Real.log x),
        (w300364 (Real.log x) v - w300364 (Real.log x') v) * w943886 (rexp v) =
      4 * (Real.log x' - Real.log x) +
        (w630800 (Real.log x') - w630800 (Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have w846707 : 0 ≤ Real.log x := Real.log_nonneg hx
  have w654578 : Real.log x ≤ Real.log x' := Real.log_le_log hx0 hxx
  have hD := w303861
  have hP := w039474
  have c1 := w558264 (Real.log x)
  have c2 := w558264 (Real.log x')
  have hwt := w304945 hx hxx hP w766775
    w114907
  set t := Real.log x
  set t' := Real.log x'
  have huv : IntegrableOn (fun v => (w507377 t v - w507377 t' v) *
      (1 + (w943886 (rexp v) * rexp (-v) - 1))) (Ioi t) := by
    refine IntegrableOn.congr_fun hwt (fun v _ => ?_) measurableSet_Ioi
    simp only [w300364]
    ring
  have hb : ∀ v, 0 ≤ v → |v + w254366 v| ≤ 0 + 2 * v :=
    fun v w573381 => w707848 w573381
  have h1 := w072564 t w846707 (f := fun v => v + w254366 v)
    (by fun_prop) hb
  have h2 := w072564 t' w846707 (f := fun v => v + w254366 v)
    (by fun_prop) hb
  have hu'v : IntegrableOn (fun v => (w162592 t v - w162592 t' v) *
      (v + w254366 v)) (Ioi t) := by
    refine (h1.sub h2).congr_fun (fun v _ => ?_) measurableSet_Ioi
    simp only [Pi.sub_apply]
    ring
  have hcont : Continuous fun v => (w507377 t v - w507377 t' v) * (v + w254366 v) := by
    fun_prop
  have w579418 : Tendsto (fun v => (w507377 t v - w507377 t' v) * (v + w254366 v))
      (𝓝[>] t) (𝓝 0) := by
    have h := (hcont.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simpa [w441350 le_rfl, w441350 w654578] using h
  have hinf : Tendsto (fun v => (w507377 t v - w507377 t' v) * (v + w254366 v))
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun v : ℝ => 24 * rexp t' * (v ^ 1 * rexp (-v))) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (24 * rexp t')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 0] with v w573381
    obtain ⟨n0, n1⟩ := w058501 w654578 v
    have hbv := w707848 w573381
    have hex : rexp (t' - v) = rexp t' * rexp (-v) := by rw [sub_eq_add_neg, Real.exp_add]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg n0]
    calc (w507377 t v - w507377 t' v) * |v + w254366 v|
        ≤ (12 * rexp (t' - v)) * (0 + 2 * v) := mul_le_mul n1 hbv (abs_nonneg _) (by positivity)
      _ = 24 * rexp t' * (v ^ 1 * rexp (-v)) := by rw [hex]; ring
  have w374571 := integral_Ioi_mul_deriv_eq_deriv_mul (a := t) (a' := 0) (b' := 0)
    (u := fun v => w507377 t v - w507377 t' v)
    (u' := fun v => w162592 t v - w162592 t' v)
    (v := fun v => v + w254366 v)
    (v' := fun v => 1 + (w943886 (rexp v) * rexp (-v) - 1))
    (fun v _ => (w697705 t v).sub (w697705 t' v))
    (fun v _ => (hasDerivAt_id' v).add (w526346 v))
    huv hu'v w579418 hinf
  beta_reduce at w374571
  have hlhs : ∫ v in Ioi t, (w300364 t v - w300364 t' v) * w943886 (rexp v) =
      ∫ v in Ioi t, (w507377 t v - w507377 t' v) *
        (1 + (w943886 (rexp v) * rexp (-v) - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    simp only [w300364]
    ring
  have hsplit : ∫ v in Ioi t, (w162592 t v - w162592 t' v) *
      (v + w254366 v) =
      (∫ v in Ioi t, w162592 t v * (v + w254366 v)) -
        ∫ v in Ioi t, w162592 t' v * (v + w254366 v) := by
    rw [← integral_sub h1 h2]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    ring
  rw [hlhs, w374571, hsplit, w165507 w846707 le_rfl,
    w165507 w846707 w654578]
  ring

end w883580
