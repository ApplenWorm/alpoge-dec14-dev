import P.M88500

set_option autoImplicit false
noncomputable section
namespace w581521.w964983.Y
open Complex Filter Topology Metric
open w810138 (ex)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {f H H' : E → ℂ}
theorem v642264 (x v : E) : Tendsto (fun t : ℂ => x + t • v) (𝓝 0) (𝓝 x) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)
theorem w241987 {x v : E} {t : ℂ} (h : AnalyticAt ℂ f (x + t • v)) : AnalyticAt ℂ (fun t : ℂ => f (x + t • v)) t :=
  AnalyticAt.comp (f := fun t : ℂ => x + t • v) h (by fun_prop)
variable [FiniteDimensional ℂ E]
theorem w088230 (hU : IsOpen U) (hc : ContinuousOn f U)
    (hd : ∀ x ∈ U, ∀ v, DifferentiableAt ℂ (fun t : ℂ => f (x + t • v)) 0) : AnalyticOnNhd ℂ f U := fun a ha => by
  let e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨r, hr, s⟩ := Metric.isOpen_iff.1 (hU.preimage e.symm.continuous) (e a) (by simpa)
  have := w174642.w247140.w124559 (f := f ∘ e.symm) hr (hc.comp e.symm.continuous.continuousOn s) fun x hx i t ht => by
    have h := hd _ (s (w174642.w247140.w215508 hx ht)) (e.symm (Pi.single i 1))
    rw [show (fun t' => (f ∘ e.symm) (Function.update x i t')) = (fun s : ℂ => f (e.symm (Function.update x i t) +
      s • e.symm (Pi.single i 1))) ∘ fun t' => t' - t from funext fun t' => congrArg f (by
        rw [← map_smul, ← map_add]; congr 1; ext j; by_cases c : j = i <;> simp [c])]
    exact (DifferentiableAt.comp t (by simpa only [id, sub_self] using h) (differentiableAt_id.sub_const t)).differentiableWithinAt
  simpa [Function.comp_def] using this.comp (e.analyticAt a)
theorem w389065 (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U) (hc : ContinuousOn H U) (h1 : ∀ x ∈ U, f x ≠ 0 → AnalyticAt ℂ H x)
    (h2 : AnalyticOnNhd ℂ H' U) (h3 : ∀ x ∈ U, f x = 0 → H x = H' x) : AnalyticOnNhd ℂ H U := w088230 hU hc fun x hx v => by
  have m : ∀ᶠ t : ℂ in 𝓝 0, x + t • v ∈ U := v642264 x v (hU.mem_nhds hx)
  rcases (w241987 (hf _ m.self_of_nhds)).eventually_eq_zero_or_eventually_ne_zero with c | c
  · exact (w241987 (h2 _ m.self_of_nhds)).differentiableAt.congr_of_eventuallyEq ((m.and c).mono fun t h => h3 _ h.1 h.2)
  · exact (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt (((m.filter_mono nhdsWithin_le_nhds).and c).mono
      fun t h => (w241987 (h1 _ h.1 h.2)).differentiableAt) (ContinuousAt.comp (f := fun t : ℂ => x + t • v)
        (hc.continuousAt (hU.mem_nhds m.self_of_nhds)) (by fun_prop))).differentiableAt
theorem w471058 (hU : IsOpen U) (l : E →L[ℂ] ℂ) {e : E} (he : l e = 1) (hH : AnalyticOnNhd ℂ H U)
    (h0 : ∀ x ∈ U, l x = 0 → H x = 0) : ∃ H₁, AnalyticOnNhd ℂ H₁ U ∧ ∀ x ∈ U, H x = l x * H₁ x := by
  classical
  have a1 : AnalyticOnNhd ℂ (fun x => fderiv ℂ H x e) U := fun x hx =>
    ((ContinuousLinearMap.apply ℂ ℂ e).analyticAt _).comp (hH.fderiv x hx)
  have a2 : ∀ x ∈ U, l x ≠ 0 → AnalyticAt ℂ (fun x => if l x = 0 then fderiv ℂ H x e else H x / l x) x := fun x hx c =>
    ((hH x hx).div (l.analyticAt x) c).congr ((l.continuous.continuousAt.eventually_ne c).mono fun y h => (if_neg h).symm)
  refine ⟨_, w389065 hU (fun x _ => l.analyticAt x) (fun x hx => ContinuousAt.continuousWithinAt ?_) a2 a1
    fun x _ c => if_pos c, fun x hx => ?_⟩
  · by_cases c : l x = 0
    swap
    · exact (a2 x hx c).continuousAt
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    have t1 : Tendsto (fun y => y - l y • e) (𝓝 x) (𝓝 x) := Continuous.tendsto' (by fun_prop) _ _ (by simp [c])
    have p : 0 < ‖e‖ + 1 := by positivity
    filter_upwards [(tendsto_id.prodMk_nhds t1).eventually ((hH x hx).hasStrictFDerivAt.isLittleO.def (div_pos ε0 p)),
      t1.eventually (hU.mem_nhds hx), Metric.tendsto_nhds.1 (a1 x hx).continuousAt ε ε0] with y w747348 w583709 w462446
    rw [if_pos c]
    split_ifs with d
    · exact w462446
    simp only [id, h0 _ w583709 (by simp [he]), sub_zero, sub_sub_cancel, map_smul, norm_smul, smul_eq_mul] at w747348
    rw [dist_eq_norm, div_sub' d, norm_div, div_lt_iff₀ (norm_pos_iff.2 d)]
    refine w747348.trans_lt ?_
    rw [mul_left_comm, mul_comm]
    exact mul_lt_mul_of_pos_right (by rw [div_mul_eq_mul_div, div_lt_iff₀ p]; linarith) (norm_pos_iff.2 d)
  · split_ifs with c
    · rw [h0 x hx c, c, zero_mul]
    · rw [mul_div_cancel₀ _ c]
end
variable {m : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {U : Set ((Fin m → ℂ) × W)}
  {H : (Fin m → ℂ) × W → ℂ}
theorem w504832 (a : ℂ) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), a + t ≠ 0 := by
  by_cases c : a = 0
  · exact eventually_mem_nhdsWithin.mono fun t h => by rwa [c, zero_add]
  · exact (ContinuousAt.eventually_ne (by fun_prop) (by simpa using c)).filter_mono nhdsWithin_le_nhds
theorem w283547 (hU : IsOpen U) (hc : ContinuousOn H U) (i : Fin m)
    (h : ∀ p ∈ U, p.1 i = 0 → (∀ j, j ≠ i → p.1 j ≠ 0) → H p = 0) : ∀ p ∈ U, p.1 i = 0 → H p = 0 := fun p hp c => by
  have t := (v642264 p (1 - Pi.single i 1, 0)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  refine tendsto_nhds_unique ((hc.continuousAt (hU.mem_nhds hp)).tendsto.comp t) (tendsto_const_nhds.congr' ?_)
  filter_upwards [t.eventually (hU.mem_nhds hp), eventually_all.2 fun j => w504832 (p.1 j)] with s a b
  exact (h _ a (by simp [c]) fun j d => by simpa [d] using b j).symm
variable [FiniteDimensional ℂ W]
theorem w660439 (hU : IsOpen U) (hH : AnalyticOnNhd ℂ H U) (h0 : ∀ p ∈ U, ∀ j, p.1 j = 0 → H p = 0) (s : Finset (Fin m)) :
    ∃ H₁, AnalyticOnNhd ℂ H₁ U ∧ ∀ p ∈ U, H p = (∏ j ∈ s, p.1 j) * H₁ p := by
  induction s using Finset.induction_on with
  | empty => exact ⟨H, hH, by simp⟩
  | insert i s hi ih =>
    obtain ⟨H₁, a, b⟩ := ih
    obtain ⟨H₂, c, d⟩ := w471058 hU ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ W))
      (e := (Pi.single i 1, 0)) (by simp) a (w283547 hU a.continuousOn i fun p hp x y =>
        (mul_eq_zero.1 ((b p hp).symm.trans (h0 p hp i x))).resolve_left
          (Finset.prod_ne_zero_iff.2 fun j hj => y j (ne_of_mem_of_not_mem hj hi)))
    exact ⟨H₂, c, fun p hp => by rw [Finset.prod_insert hi, b p hp, d p hp, mul_comm (p.1 i), mul_assoc]; rfl⟩

def w553964 (M : ℕ) (q : ℂ) : ℂ := (M / Real.pi : ℝ) * (-I * log q)
variable {M : ℕ} (M0 : 0 < M)
include M0
theorem w623490 (z : ℂ) : ex (z / (2 * M)) = exp ((Real.pi / M : ℝ) * (I * z)) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [ex]; congr 1; push_cast; field_simp
theorem w650644 (z : ℂ) : ‖ex (z / (2 * M))‖ = Real.exp (-(Real.pi / M * z.im)) := by
  rw [w623490 M0, norm_exp, re_ofReal_mul, I_mul_re, mul_neg]
theorem w177193 {q : ℂ} (h : q ≠ 0) : ex (w553964 M q / (2 * M)) = q := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [w623490 M0, w553964, show ((Real.pi / M : ℝ) : ℂ) * (I * ((M / Real.pi : ℝ) * (-I * log q))) = -(I * I) * log q by
    push_cast; field_simp, I_mul_I, neg_neg, one_mul, exp_log h]
theorem w698267 {η : ℝ} (z : ℂ) : ‖ex (z / (2 * M))‖ < Real.exp (Real.pi * η / M) ↔ -η < z.im := by
  rw [w650644 M0, Real.exp_lt_exp, mul_div_right_comm, ← mul_neg, mul_lt_mul_iff_right₀ (by have := Real.pi_pos; positivity),
    neg_lt]
theorem w832570 {η : ℝ} {q : Fin m → ℂ} (h : q ∈ ball 0 (Real.exp (Real.pi * η / M))) {j} (c : q j ≠ 0) :
    -η < (w553964 M (q j)).im := (w698267 M0 _).1 (by rw [w177193 M0 c]; exact (norm_le_pi_norm q j).trans_lt (mem_ball_zero_iff.1 h))
theorem w179394 {η : ℝ} {z : Fin m → ℂ} (h : ∀ j, -η < (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ ball 0 (Real.exp (Real.pi * η / M)) :=
  mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => (w698267 M0 _).2 (h j))

theorem ext {η : ℝ} (w512593 : 0 < η) {O : Set W} (hO : IsOpen O) {F : (Fin m → ℂ) × W → ℂ}
    (w464246 : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, AnalyticAt ℂ F (z, w))
    (w443008 : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, ∀ n : Fin m → ℤ, F ((fun j => (2 * M * n j : ℂ)) + z, w) = F (z, w))
    (w779923 : ∀ w₀ ∈ O, ∃ (C : ℝ) (c : ℕ), ∀ᶠ w in 𝓝 w₀, ∀ z, (∀ j, -η < (z j).im) → ‖F (z, w)‖ ≤ C * (1 + ‖z‖) ^ c) :
    ∃ Θ, AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ O) ∧
      (∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, Θ (fun j => ex (z j / (2 * M)), w) = F (z, w)) ∧
      ((∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, ∀ j,
        Tendsto (fun t : ℝ => F ((Pi.single j (I * t) : Fin m → ℂ) + z, w)) atTop (𝓝 0)) →
        ∀ p ∈ ball (0 : Fin m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, (∃ j, p.1 j = 0) → Θ p = 0) := by
  have hU := (isOpen_ball (x := (0 : Fin m → ℂ)) (ε := Real.exp (Real.pi * η / M))).prod hO
  have MC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have δ0 : 0 < Real.pi / M := div_pos Real.pi_pos (Nat.cast_pos.2 M0)
  have w106960 : ∀ z, ex z ≠ 0 := fun z => exp_ne_zero _
  have xa : ∀ a b : ℂ, ex ((a + b) / (2 * M)) = ex (a / (2 * M)) * ex (b / (2 * M)) := fun a b => by
    rw [ex, add_div, mul_add, exp_add]; rfl
  obtain ⟨G, hG⟩ : ∃ G : (Fin m → ℂ) × W → ℂ, ∀ p, G p = F (fun j => w553964 M (p.1 j), p.2) := ⟨_, fun _ => rfl⟩
  have key : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, G (fun j => ex (z j / (2 * M)), w) = F (z, w) := fun z hz w hw => by
    choose n hn using fun j => exp_eq_exp_iff_exists_int.1 (w177193 M0 (w106960 (z j / (2 * M))))
    rw [hG, ← w443008 z hz w hw n]
    congr 2; ext j
    have := mul_left_cancel₀ two_pi_I_ne_zero ((hn j).trans (by ring : _ = 2 * Real.pi * I * (z j / (2 * M) + n j)))
    rw [div_eq_iff (mul_ne_zero two_ne_zero MC)] at this
    refine this.trans ?_
    rw [Pi.add_apply, add_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero MC), add_comm, mul_comm]
  have pj : ∀ j p, AnalyticAt ℂ (fun x : (Fin m → ℂ) × W => x.1 j) p := fun j p =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).comp (ContinuousLinearMap.fst ℂ _ W)).analyticAt p
  have aG : ∀ p ∈ ball (0 : Fin m → ℂ) (Real.exp (Real.pi * η / M)) ×ˢ O, ∏ j, p.1 j ≠ 0 → AnalyticAt ℂ G p := fun p hp c => by
    have c := fun j => Finset.prod_ne_zero_iff.1 c j (Finset.mem_univ j)
    have a : AnalyticAt ℂ (fun x : (Fin m → ℂ) × W => (fun j => w553964 M (p.1 j) + w553964 M (x.1 j / p.1 j), x.2)) p :=
      (analyticAt_pi_iff.2 fun j => analyticAt_const.add (analyticAt_const.mul (analyticAt_const.mul
        (AnalyticAt.clog ((pj j p).fun_div analyticAt_const (c j)) (by simp [c j]))))).prod analyticAt_snd
    refine ((w464246 _ (fun j => w832570 M0 hp.1 (c j)) _ hp.2).comp_of_eq a (by simp [c, w553964])).congr ?_
    filter_upwards [hU.mem_nhds hp, eventually_all.2 fun j =>
      ContinuousAt.eventually_ne (g := fun x : (Fin m → ℂ) × W => x.1 j) (by fun_prop) (c j)] with x h1 h2
    have e : ∀ j, ex ((w553964 M (p.1 j) + w553964 M (x.1 j / p.1 j)) / (2 * M)) = x.1 j := fun j => by
      rw [xa, w177193 M0 (c j), w177193 M0 (div_ne_zero (h2 j) (c j)), mul_div_cancel₀ _ (c j)]
    rw [Function.comp_apply, ← key _ (fun j => (w698267 M0 _).1 (by
      rw [e]; exact (norm_le_pi_norm x.1 j).trans_lt (mem_ball_zero_iff.1 h1.1))) _ h1.2]
    simp only [e]
  have w492692 : ∀ p, AnalyticAt ℂ (fun p : (Fin m → ℂ) × W => ∏ j, p.1 j) p := fun p =>
    Finset.analyticAt_fun_prod _ fun j _ => pj j p
  obtain ⟨Θ, a1, a2⟩ := w660439 hU (w389065 (H := fun p => (∏ j, p.1 j) * G p) (H' := 0) hU (fun p _ => w492692 p) (fun p hp => by
      by_cases c : ∏ j, p.1 j = 0
      swap
      · exact ((w492692 p).mul (aG p hp c)).continuousAt.continuousWithinAt
      obtain ⟨C, k, hC⟩ := w779923 _ hp.2
      obtain ⟨δ, hδ⟩ : ∃ δ, δ = Real.pi / M := ⟨_, rfl⟩
      rw [← hδ] at δ0
      refine ContinuousAt.continuousWithinAt ?_
      rw [ContinuousAt, c, zero_mul]
      refine squeeze_zero_norm' (a := fun x => √(‖∏ j, x.1 j‖ * (C ^ 2 * ((2 * k).factorial / δ ^ (2 * k) *
        Real.exp (δ * (1 + M + η + m * η)))))) ?_ (Continuous.tendsto' (by fun_prop) _ _ (by simp only [c]; simp))
      filter_upwards [hU.mem_nhds hp, continuous_snd.continuousAt.eventually hC] with x h1 h2
      refine Real.le_sqrt_of_sq_le ?_
      by_cases d : ∏ j, x.1 j = 0
      · simp only [d]; simp
      have d := fun j => Finset.prod_ne_zero_iff.1 d j (Finset.mem_univ j)
      have w674330 := fun j => w832570 M0 h1.1 (d j)
      have w747348 := h2 _ w674330
      have e1 : ‖∏ j, x.1 j‖ = Real.exp (-(δ * ∑ j, (w553964 M (x.1 j)).im)) := by
        rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        exact Finset.prod_congr rfl fun j _ => by rw [hδ, ← w650644 M0, w177193 M0 (d j)]
      have s0 : ∑ j, ((w553964 M (x.1 j)).im + η) = ∑ j, (w553964 M (x.1 j)).im + m * η := by simp [Finset.sum_add_distrib]
      have s1 : 0 ≤ ∑ j, ((w553964 M (x.1 j)).im + η) := Finset.sum_nonneg fun j _ => by linarith [w674330 j]
      have w583709 : ‖fun j => w553964 M (x.1 j)‖ ≤ M + η + ∑ j, ((w553964 M (x.1 j)).im + η) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (norm_le_abs_re_add_abs_im _).trans (by
          have r1 : |(w553964 M (x.1 j)).re| ≤ M := by
            rw [w553964, re_ofReal_mul, neg_mul, neg_re, I_mul_re, neg_neg, log_im, abs_mul, abs_of_nonneg (by positivity),
              div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
            exact mul_le_mul_of_nonneg_left (abs_arg_le_pi _) (Nat.cast_nonneg M)
          have r2 := Finset.single_le_sum (f := fun j => (w553964 M (x.1 j)).im + η) (fun j _ => by linarith [w674330 j])
            (Finset.mem_univ j)
          have w080042 : |(w553964 M (x.1 j)).im| ≤ η + ∑ j, ((w553964 M (x.1 j)).im + η) := abs_le.2 ⟨by linarith [w674330 j], by linarith⟩
          linarith)
      rw [s0] at w583709
      have n0 := norm_nonneg fun j => w553964 M (x.1 j)
      rw [← hG] at w747348
      generalize ‖fun j => w553964 M (x.1 j)‖ = u at w747348 w583709 n0
      generalize ∑ j, (w553964 M (x.1 j)).im = T at e1 w583709
      have w462446 := (Real.pow_div_factorial_le_exp (δ * (1 + u)) (by positivity) (2 * k)).trans
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith : 1 + u ≤ 1 + M + η + m * η + T) δ0.le))
      rw [div_le_iff₀ (by positivity), mul_pow, mul_add δ _ T, Real.exp_add, ← le_div_iff₀' (by positivity)] at w462446
      rw [norm_mul, mul_pow, sq, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [e1, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) w747348 2).trans ?_
      rw [mul_pow, ← pow_mul, mul_comm k]
      exact (mul_le_mul_of_nonneg_left w462446 (sq_nonneg C)).trans_eq (by ring))
    (fun p hp c => (w492692 p).mul (aG p hp c)) analyticOnNhd_const fun p _ c => by rw [c, zero_mul]; rfl)
    (fun p _ j c => by rw [Finset.prod_eq_zero (Finset.mem_univ j) c, zero_mul]) Finset.univ
  have val : ∀ z, (∀ j, -η < (z j).im) → ∀ w ∈ O, Θ (fun j => ex (z j / (2 * M)), w) = F (z, w) := fun z hz w hw =>
    (mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => w106960 _) (a2 (_, w) ⟨w179394 M0 hz, hw⟩)).symm.trans (key z hz w hw)
  refine ⟨Θ, a1, val, fun h p hp ⟨i, c⟩ => w283547 hU a1.continuousOn i (fun p hp c d => ?_) p hp c⟩
  have hz : ∀ j, -η < (w553964 M (p.1 j)).im := fun j => by
    by_cases e : j = i
    · rw [e, c]; simpa [w553964]
    · exact w832570 M0 hp.1 (d j e)
  refine tendsto_nhds_unique ((a1 p hp).continuousAt.tendsto.comp (f := fun t : ℝ => (fun j =>
    ex (((Pi.single i (I * t) : Fin m → ℂ) + (fun j => w553964 M (p.1 j)) : Fin m → ℂ) j / (2 * M)), p.2))
      (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j => ?_) tendsto_const_nhds)) ((h _ hz _ hp.2 i).congr' ?_)
  · by_cases e : j = i
    · rw [e, c, tendsto_zero_iff_norm_tendsto_zero]
      simp only [w650644 M0, Pi.add_apply, Pi.single_eq_same, c, w553964, log_zero, mul_zero, add_zero, I_mul_im, ofReal_re]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop δ0)
    · simp only [Pi.add_apply, Pi.single_eq_of_ne e, zero_add, w177193 M0 (d j e), tendsto_const_nhds]
  · filter_upwards [eventually_ge_atTop 0] with t ht
    refine (val _ (fun j => ?_) _ hp.2).symm
    have := hz j
    by_cases e : j = i
    · subst e; simp only [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]; linarith
    · simpa only [Pi.add_apply, Pi.single_eq_of_ne e, zero_add]

end w581521.w964983.Y
