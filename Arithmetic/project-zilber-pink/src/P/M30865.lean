module

public import P.M35344

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology w225407

noncomputable def w197371 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (∑ k, a k * rexp (-r k * u)) * D (t + u)

theorem w838227 {n : ℕ} (a r : Fin n → ℝ) (D : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    w197371 a r D t = w197371 a r (fun v => D (max v 0)) t := by
  unfold w197371
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  simp only [max_eq_left (by linarith : (0 : ℝ) ≤ t + u)]

theorem w013877 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzWith L D) {t : ℝ} (ht : 0 ≤ t) :
    w197371 a r D t = ∑ k, a k * w946749 (r k) D t := by
  unfold w197371 w946749
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ => by
    simpa only [mul_assoc] using (w287658 hD (hr k) ht).const_mul (a k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [mul_assoc]

theorem w962179 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) :
    ∃ L' : NNReal, LipschitzOnWith L' (w197371 a r D) (Set.Ici 0) := by
  have hL := w602628 hD
  have hK : 0 ≤ ∑ k, |a k| * (L / r k) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (abs_nonneg _) (div_nonneg L.coe_nonneg (hr k).le)
  refine ⟨Real.toNNReal (∑ k, |a k| * (L / r k)), LipschitzOnWith.of_dist_le_mul
    fun t ht t' ht' => ?_⟩
  rw [Real.coe_toNNReal _ hK, w838227 a r D ht, w838227 a r D ht',
    w013877 hr hL ht, w013877 hr hL ht', dist_eq_norm,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← mul_sub, norm_mul, Real.norm_eq_abs, mul_assoc]
  gcongr
  rw [← dist_eq_norm]
  exact w988490 hL (hr k) ht ht'

theorem w413231 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal} {c : ℝ}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) (hc : Tendsto D atTop (𝓝 c)) :
    Tendsto (w197371 a r D) atTop (𝓝 (c * ∑ k, a k / r k)) := by
  have hL := w602628 hD
  have hc' : Tendsto (fun v => D (max v 0)) atTop (𝓝 c) :=
    hc.congr' ((eventually_ge_atTop 0).mono fun v w573381 => by simp only [max_eq_left w573381])
  have hlim := tendsto_finsetSum Finset.univ fun k _ =>
    (w898609 hL (hr k) hc').const_mul (a k)
  have w107972 : c * ∑ k, a k / r k = ∑ k, a k * (c / r k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [w107972]
  refine hlim.congr' ((eventually_ge_atTop 0).mono fun t ht => ?_)
  rw [w838227 a r D ht, w013877 hr hL ht]

theorem w165440 {n : ℕ} {a r : Fin n → ℝ} {D : ℝ → ℝ} {L : NNReal}
    (hr : ∀ k, 0 < r k) (hD : LipschitzOnWith L D (Set.Ici 0)) {s : ℂ} (hs : 0 < s.re)
    (hsr : ∀ k, s ≠ r k) :
    ∫ t in Set.Ioi (0 : ℝ), (w197371 a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, a k * ((∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-s * t)) -
        ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-(r k : ℂ) * t)) / (r k - s) := by
  have hL := w602628 hD
  have w739702 : ∀ z : ℂ, ∫ t in Set.Ioi (0 : ℝ), (D t : ℂ) * Complex.exp (-z * t) =
      ∫ t in Set.Ioi (0 : ℝ), (D (max t 0) : ℂ) * Complex.exp (-z * t) := fun z =>
    setIntegral_congr_fun measurableSet_Ioi fun t ht => by
      have ht' : (0 : ℝ) < t := ht
      simp only [max_eq_left ht'.le]
  have w167635 : ∀ t ∈ Set.Ioi (0 : ℝ), (w197371 a r D t : ℂ) * Complex.exp (-s * t) =
      ∑ k, (a k : ℂ) * ((w946749 (r k) (fun v => D (max v 0)) t : ℂ) *
        Complex.exp (-s * t)) := fun t ht => by
    have ht' : (0 : ℝ) < t := ht
    rw [w838227 a r D ht'.le, w013877 hr hL ht'.le]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi w167635, integral_finsetSum _ fun k _ =>
    (w056480 hL (hr k) hs).const_mul _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, w052733 hL (hr k) hs (hsr k), w739702 s, w739702 (r k)]
  ring

end w883580
