import Mathlib

set_option autoImplicit false

noncomputable section
namespace w228282.w468798.P
open Complex Filter Topology Metric Asymptotics Bornology

def E (u : ℂ) : ℂ := exp (4 * I * u)

theorem w122294 (u : ℂ) : E u ≠ 0 := exp_ne_zero _

theorem w222115 (u : ℂ) : ‖E u‖⁻¹ = Real.exp (4 * u.im) := by
  rw [E, norm_exp, ← Real.exp_neg]
  congr 1
  simp

theorem w790590 {u : ℂ} (h : 0 < u.im) : ‖E u‖ < 1 := by
  rw [← inv_inv ‖E u‖, w222115]
  exact inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.2 (by linarith))

theorem w178654 {s : ℂ} (h : s ≠ 0) : ∃ u, E u = s ∧ |u.re| ≤ 1 ∧ u.im = -Real.log ‖s‖ / 4 := by
  refine ⟨-I * log s / 4, ?_, ?_, ?_⟩
  · rw [E, show 4 * I * (-I * log s / 4) = log s by linear_combination (-log s) * I_mul_I, exp_log h]
  · have h1 := abs_le.1 (abs_arg_le_pi s)
    have h2 := Real.pi_le_four
    simp only [div_ofNat_re, mul_re, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im, log_im]
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2]
  · simp [log_re]

variable {d : Type} [Fintype d]

def w733139 (h : MvPolynomial d ℂ) (a : ℂ → d → ℂ) : Prop :=
  AnalyticOnNhd ℂ a {u | 0 < u.im} ∧ (∀ u ∈ {u : ℂ | 0 < u.im}, MvPolynomial.eval (a u) h ≠ 0) ∧
    ∃ C : ℝ, ∀ u ∈ {u : ℂ | 0 < u.im}, ‖a u‖ ≤ C * Real.exp (C * u.im) ∧
      ‖MvPolynomial.eval (a u) h‖⁻¹ ≤ C * Real.exp (C * u.im)

omit [Fintype d] in
theorem w865556 (h : MvPolynomial d ℂ) (w z : d → ℂ) :
    ∃ p : Polynomial ℂ, ∀ t, p.eval t = MvPolynomial.eval (w + t • z) h := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp⟩
  | add p q hp hq =>
    obtain ⟨p', hp⟩ := hp
    obtain ⟨q', hq⟩ := hq
    exact ⟨p' + q', by simp [hp, hq]⟩
  | mul_X p i hp =>
    obtain ⟨p', hp⟩ := hp
    exact ⟨p' * (Polynomial.C (w i) + Polynomial.X * Polynomial.C (z i)), by simp [hp, mul_comm (z i)]⟩

theorem w792563 (h : MvPolynomial d ℂ) (w z : d → ℂ) (G : ℂ → ℂ) (hG : Differentiable ℂ fun u => G (E u))
    (c : ℝ) (n : ℕ) (hb : ∀ s : ℂ, s ≠ 0 → ‖s‖ < 1 → ‖G s‖ ≤ c * ‖s‖⁻¹ ^ n ∧
      MvPolynomial.eval (w + G s • z) h ≠ 0 ∧ ‖MvPolynomial.eval (w + G s • z) h‖⁻¹ ≤ c * ‖s‖⁻¹ ^ n) :
    w733139 h fun u => w + G (E u) • z := by
  refine ⟨fun u _ => analyticAt_const.add ((hG.analyticAt u).smul analyticAt_const),
    fun u hu => (hb _ (w122294 u) (w790590 hu)).2.1, ‖w‖ + |c| * ‖z‖ + |c| + 4 * n, fun u hu => ?_⟩
  obtain ⟨h1, -, h2⟩ := hb _ (w122294 u) (w790590 hu)
  have hu0 : 0 < u.im := hu
  have a1 := norm_nonneg w
  have a2 : 0 ≤ |c| * ‖z‖ := by positivity
  have a3 := abs_nonneg c
  have w560602 : (0 : ℝ) ≤ 4 * n := by positivity
  set X := Real.exp ((‖w‖ + |c| * ‖z‖ + |c| + 4 * n) * u.im) with hX
  have w747348 : 1 ≤ X := Real.one_le_exp (by positivity)
  have w583709 : c * ‖E u‖⁻¹ ^ n ≤ |c| * X := by
    refine mul_le_mul (le_abs_self c) ?_ (by positivity) a3
    rw [w222115, ← Real.exp_nat_mul, hX, Real.exp_le_exp]
    nlinarith
  constructor
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    nlinarith [mul_le_mul_of_nonneg_right (h1.trans w583709) (norm_nonneg z)]
  · nlinarith

theorem w656194 (h : MvPolynomial d ℂ) (w z : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) (a : ℂ) :
    ∃ ρ : ℝ, 0 < ρ ∧ w733139 h fun u => w + (a + ρ * E u) • z := by
  obtain ⟨p, hp⟩ := w865556 h w z
  have p0 : p ≠ 0 := fun e => hw (by simpa [e] using (hp 0).symm)
  obtain ⟨q, hq, hd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p p0 a
  generalize Polynomial.rootMultiplicity a p = n at hq
  have q0 : 0 < ‖q.eval a‖ := norm_pos_iff.2 fun e => hd (Polynomial.dvd_iff_isRoot.2 e)
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (q.continuous.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self q0)))
  refine ⟨ρ, hρ, w792563 h w z (fun s => a + ρ * s) (by unfold E; fun_prop)
    (‖a‖ + ρ + ρ⁻¹ ^ n * (‖q.eval a‖ / 2)⁻¹) n fun s s0 s1 => ?_⟩
  have s2 : 0 < ‖s‖ := norm_pos_iff.2 s0
  have e1 : ‖(ρ : ℂ) * s‖ = ρ * ‖s‖ := by rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have h1 : ‖q.eval a‖ / 2 < ‖q.eval (a + ρ * s)‖ := hb _ (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, e1]
    exact mul_lt_of_lt_one_right hρ s1)
  have h2 : 1 ≤ ‖s‖⁻¹ ^ n := one_le_pow₀ ((one_le_inv₀ s2).2 s1.le)
  have h3 : ‖MvPolynomial.eval (w + (a + ρ * s) • z) h‖ = (ρ * ‖s‖) ^ n * ‖q.eval (a + ρ * s)‖ := by
    rw [← hp, hq, ← e1]
    simp
  have h4 : 0 ≤ ρ⁻¹ ^ n * (‖q.eval a‖ / 2)⁻¹ := by positivity
  have h5 := norm_nonneg a
  refine ⟨(norm_add_le _ _).trans ?_, norm_pos_iff.1 ?_, ?_⟩
  · rw [e1]
    nlinarith
  · rw [h3]
    exact mul_pos (by positivity) (by linarith)
  · rw [h3, mul_inv, ← inv_pow, mul_inv, mul_pow]
    calc _ ≤ ρ⁻¹ ^ n * ‖s‖⁻¹ ^ n * (‖q.eval a‖ / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) h1.le) (by positivity)
      _ ≤ _ := by nlinarith

theorem w894705 (h : MvPolynomial d ℂ) (w z : d → ℂ) (hw : MvPolynomial.eval w h ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ w733139 h fun u => w + (R * (E u)⁻¹) • z := by
  obtain ⟨p, hp⟩ := w865556 h w z
  have p0 : p.eval 0 ≠ 0 := by simpa [hp] using hw
  obtain ⟨c, hc, R, hR, hb⟩ : ∃ c : ℝ, 0 < c ∧ ∃ R : ℝ, 0 < R ∧ ∀ t : ℂ, R ≤ ‖t‖ → c ≤ ‖p.eval t‖ := by
    by_cases hd : 0 < p.degree
    · have := (p.tendsto_norm_atTop hd (l := comap norm atTop) (z := id) tendsto_comap).eventually_ge_atTop 1
      obtain ⟨R, hR⟩ := eventually_atTop.1 (eventually_comap.1 this)
      exact ⟨1, one_pos, max R 1, by positivity, fun t ht => hR _ ((le_max_left _ _).trans ht) t rfl⟩
    · refine ⟨_, norm_pos_iff.2 p0, 1, one_pos, fun t _ => ?_⟩
      rw [Polynomial.eq_C_of_degree_le_zero (not_lt.1 hd)]
      simp
  refine ⟨R, hR, w792563 h w z (fun s => R * s⁻¹)
    (Differentiable.const_mul (Differentiable.inv (by unfold E; fun_prop) w122294) _) (R + c⁻¹) 1 fun s s0 s1 => ?_⟩
  have h2 : 1 ≤ ‖s‖⁻¹ := (one_le_inv₀ (norm_pos_iff.2 s0)).2 s1.le
  have e1 : ‖(R : ℂ) * s⁻¹‖ = R * ‖s‖⁻¹ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hR, norm_inv]
  have h1 := hb (R * s⁻¹) (by rw [e1]; nlinarith)
  have h3 : 0 < c⁻¹ := inv_pos.2 hc
  rw [← hp, pow_one, e1]
  exact ⟨by nlinarith, norm_pos_iff.1 (by linarith), (inv_anti₀ hc h1).trans (by nlinarith)⟩

theorem w671940 (a : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : Tendsto (fun t : ℂ => (t - a) / ρ) (𝓝[≠] a) (𝓝[≠] 0) := by
  have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun t ht =>
    div_ne_zero (sub_ne_zero.2 ht) h0⟩
  have : ContinuousAt (fun t : ℂ => (t - a) / ρ) a := by fun_prop
  simpa using this.tendsto.mono_left nhdsWithin_le_nhds

theorem w449767 {R : ℝ} (hR : 0 < R) : Tendsto (fun t : ℂ => R * t⁻¹) (cobounded ℂ) (𝓝[≠] 0) := by
  have h0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_inv₀_cobounded.const_mul (R : ℂ),
    (eventually_ne_cobounded 0).mono fun t ht => mul_ne_zero h0 (inv_ne_zero ht)⟩

theorem deep (Y : ℝ) : ∀ᶠ s : ℂ in 𝓝[≠] 0, ∃ u, E u = s ∧ |u.re| ≤ 1 ∧ Y ≤ u.im ∧
    u.im = -Real.log ‖s‖ / 4 := by
  have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < Real.exp (-(4 * Y)) :=
    mem_of_superset (ball_mem_nhds 0 (Real.exp_pos _)) fun s hs => mem_ball_zero_iff.1 hs
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with s h2 h3
  obtain ⟨u, a1, a2, a3⟩ := w178654 (show s ≠ 0 from h3)
  have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 h3)).2 h2
  exact ⟨u, a1, a2, by linarith, a3⟩

theorem w830953 (g : ℂ → ℂ)
    (h : ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖g (E u)‖ ≤ C * Real.exp (C * u.im)) :
    ∃ N : ℕ, g =O[𝓝[≠] 0] fun s : ℂ => s⁻¹ ^ N := by
  obtain ⟨C, h⟩ := h
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, IsBigO.of_bound |C| ((deep 1).mono ?_)⟩
  rintro _ ⟨u, rfl, a1, a2, -⟩
  refine (h u a1 a2).trans (mul_le_mul (le_abs_self C) ?_ (Real.exp_pos _).le (abs_nonneg C))
  rw [norm_pow, norm_inv, w222115, ← Real.exp_nat_mul, Real.exp_le_exp]
  have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

theorem w585393 : (fun _ : ℂ => (1 : ℂ)) =O[cobounded ℂ] fun t : ℂ => t :=
  IsBigO.of_bound 1 ((eventually_cobounded_le_norm 1).mono fun t ht => by simpa using ht)

theorem w984102 {m n : ℕ} (h : m ≤ n) : (fun t : ℂ => t ^ m) =O[cobounded ℂ] fun t : ℂ => t ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [pow_add] using (isBigO_refl (fun t : ℂ => t ^ m) _).mul (w585393.pow k)

theorem w602330 (N : ℕ) : ∀ F : ℂ → ℂ, Differentiable ℂ F → (F =O[cobounded ℂ] fun t : ℂ => t ^ N) →
    ∃ Q : Polynomial ℂ, ∀ t, F t = Q.eval t := by
  have key : ∀ (F : ℂ → ℂ) (n : ℕ), (F =O[cobounded ℂ] fun t : ℂ => t ^ n) →
      dslope F 0 =O[cobounded ℂ] fun t : ℂ => t⁻¹ * t ^ n := by
    intro F n h
    have h1 : (fun _ : ℂ => F 0) =O[cobounded ℂ] fun t : ℂ => t ^ n := by
      simpa using (w984102 (Nat.zero_le n)).const_mul_left (F 0)
    refine ((isBigO_refl (fun t : ℂ => t⁻¹) _).mul (h.sub h1)).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with t ht
    rw [dslope_of_ne _ ht, slope_def_module]
    simp
  have w396367 : ∀ F : ℂ → ℂ, Differentiable ℂ F → Differentiable ℂ (dslope F 0) := fun F h =>
    differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 h.differentiableOn)
  have fin : ∀ (F : ℂ → ℂ) (Q : Polynomial ℂ), (∀ t, dslope F 0 t = Q.eval t) →
      ∃ Q : Polynomial ℂ, ∀ t, F t = Q.eval t := fun F Q h =>
    ⟨Polynomial.C (F 0) + Polynomial.X * Q, fun t => by
      have := sub_smul_dslope F 0 t
      simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ← h]
      rw [sub_zero, smul_eq_mul] at this
      linear_combination -this⟩
  induction N with
  | zero =>
    intro F hF h
    refine fin F 0 fun t => ?_
    rw [Polynomial.eval_zero]
    refine (w396367 F hF).apply_eq_of_tendsto_cocompact t ?_
    rw [← cobounded_eq_cocompact]
    exact (key F 0 h).trans_tendsto (by simpa using tendsto_inv₀_cobounded)
  | succ n ih =>
    intro F hF h
    obtain ⟨Q, hQ⟩ := ih _ (w396367 F hF) ((key F _ h).congr' EventuallyEq.rfl (by
      filter_upwards [eventually_ne_cobounded (0 : ℂ)] with t ht
      field_simp
      ring))
    exact fin F Q hQ

theorem w883527 (p : Polynomial ℂ) : (fun t => p.eval t) =O[cobounded ℂ] fun t : ℂ => t ^ p.natDegree := by
  simp only [Polynomial.eval_eq_sum_range]
  exact IsBigO.fun_sum fun i hi => (w984102 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul_left _

theorem w723175 (p : Polynomial ℂ) (p0 : p ≠ 0) (f : ℂ → ℂ) (hf : ∀ t, p.eval t ≠ 0 → DifferentiableAt ℂ f t)
    (h1 : ∀ a, ∃ N : ℕ, f =O[𝓝[≠] a] fun t : ℂ => (t - a)⁻¹ ^ N)
    (h2 : ∃ N : ℕ, f =O[cobounded ℂ] fun t : ℂ => t ^ N) :
    ∃ (N : ℕ) (Q : Polynomial ℂ), ∀ t, p.eval t ^ N * f t = Q.eval t := by
  classical
  choose n hn using h1
  obtain ⟨m, hm⟩ := h2
  refine ⟨p.roots.toFinset.sup n + 1, w602330 (p.natDegree * (p.roots.toFinset.sup n + 1) + m) _
    (fun a => ?_) (by simpa only [pow_add _ _ m, pow_mul] using ((w883527 p).pow _).mul hm)⟩
  have hd : ∀ t, p.eval t ≠ 0 →
      DifferentiableAt ℂ (fun t => p.eval t ^ (p.roots.toFinset.sup n + 1) * f t) t := fun t ht =>
    (p.differentiableAt.pow _).mul (hf t ht)
  by_cases ha : p.eval a = 0
  swap
  · exact hd a ha
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (mem_of_superset (nhdsNE_le_cofinite a (Polynomial.finite_setOf_isRoot p0).compl_mem_cofinite) hd) ?_).differentiableAt
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n)
    (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 ha)))
  rw [hk, ← continuousWithinAt_compl_self, ContinuousWithinAt, ha, zero_pow (Nat.succ_ne_zero _), zero_mul]
  have w747348 : (fun t => p.eval t) =O[𝓝[≠] a] fun t : ℂ => t - a := by
    simpa [ha] using (p.differentiableAt (x := a)).isBigO_sub.mono nhdsWithin_le_nhds
  refine ((w747348.pow _).mul (hn a)).trans_tendsto ?_
  have w583709 : Tendsto (fun t : ℂ => (t - a) ^ (k + 1)) (𝓝[≠] a) (𝓝 0) := by
    have : ContinuousAt (fun t : ℂ => (t - a) ^ (k + 1)) a := by fun_prop
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine w583709.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  have : t - a ≠ 0 := sub_ne_zero.2 ht
  simp only [inv_pow]
  field_simp
  ring

theorem w340133 (Q : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun t => Q.eval t) = fun t => (Polynomial.derivative^[k] Q).eval t := by
  induction k with
  | zero => simp
  | succ k ih =>
    funext t
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply', Polynomial.deriv]

theorem w967427 {k : ℕ} (m : ContinuousMultilinearMap ℂ (fun _ : Fin k => d → ℂ) ℂ) :
    ∃ P : MvPolynomial d ℂ, ∀ z, m (fun _ => z) = MvPolynomial.eval z P := by
  classical
  refine ⟨∑ r : Fin k → d, (∏ i, MvPolynomial.X (r i)) * MvPolynomial.C (m fun i => Pi.single (r i) 1),
    fun z => ?_⟩
  have : (fun _ : Fin k => z) = fun _ => ∑ j, z j • (Pi.single j 1 : d → ℂ) := by
    funext i j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [this, ContinuousMultilinearMap.map_sum]
  simp [ContinuousMultilinearMap.map_smul_univ]

theorem w117377 (h : MvPolynomial d ℂ) (f : (d → ℂ) → ℂ) (hU : IsConnected {w | MvPolynomial.eval w h ≠ 0})
    (hf : AnalyticOnNhd ℂ f {w | MvPolynomial.eval w h ≠ 0})
    (hg : ∀ a, w733139 h a → ∃ C : ℝ, ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖f (a u)‖ ≤ C * Real.exp (C * u.im)) :
    ∃ (N : ℕ) (P : MvPolynomial d ℂ), ∀ w, MvPolynomial.eval w h ≠ 0 →
      MvPolynomial.eval w h ^ N * f w = MvPolynomial.eval w P := by
  obtain ⟨w, hw⟩ := hU.nonempty
  have ev : ∀ (P : MvPolynomial d ℂ) x, AnalyticAt ℂ (fun y => MvPolynomial.eval y P) x := fun P x =>
    AnalyticOnNhd.eval_mvPolynomial P x trivial
  have w464246 : ∀ N : ℕ, AnalyticOnNhd ℂ (fun x => MvPolynomial.eval x h ^ N * f x)
      {w | MvPolynomial.eval w h ≠ 0} := fun N x hx => ((ev h x).pow N).mul (hf x hx)
  have w846900 : ∀ N : ℕ, AnalyticAt ℂ (fun y => MvPolynomial.eval (w + y) h ^ N * f (w + y)) 0 := fun N =>
    AnalyticAt.comp_of_eq (g := fun x => MvPolynomial.eval x h ^ N * f x) (f := fun y => w + y) (w464246 N w hw)
      (analyticAt_const.add analyticAt_id) (add_zero w)
  choose p hp using w846900
  choose P hP using fun N k => w967427 (p N k)
  have cover : ∀ z : d → ℂ, ∃ i : ℕ × ℕ, ∀ k, i.2 ≤ k → MvPolynomial.eval z (P i.1 k) = 0 := by
    intro z
    obtain ⟨q, hq⟩ := w865556 h w z
    obtain ⟨N, Q, hQ⟩ := w723175 q (fun e => hw (by simpa [e] using (hq 0).symm)) (fun t => f (w + t • z))
      (fun t ht => DifferentiableAt.comp (g := f) (f := fun t : ℂ => w + t • z) t
        (hf _ (by rwa [hq] at ht)).differentiableAt (by fun_prop))
      (fun a => by
        obtain ⟨ρ, hρ, ht⟩ := w656194 h w z hw a
        obtain ⟨N, hN⟩ := w830953 (fun s => f (w + (a + ρ * s) • z)) (hg _ ht)
        have h0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
        refine ⟨N, IsBigO.of_const_mul_right (c := (ρ : ℂ) ^ N)
          ((hN.comp_tendsto (w671940 a hρ)).congr (fun t => ?_) fun t => ?_)⟩
        · simp only [Function.comp, mul_div_cancel₀ _ h0, add_sub_cancel]
        · simp only [Function.comp, inv_div, div_eq_mul_inv (ρ : ℂ), mul_pow])
      (by
        obtain ⟨R, hR, ht⟩ := w894705 h w z hw
        obtain ⟨N, hN⟩ := w830953 (fun s => f (w + (R * s⁻¹) • z)) (hg _ ht)
        have h0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
        refine ⟨N, IsBigO.of_const_mul_right (c := (R : ℂ)⁻¹ ^ N)
          ((hN.comp_tendsto (w449767 hR)).congr (fun t => ?_) fun t => ?_)⟩
        · simp only [Function.comp, mul_inv, inv_inv, mul_inv_cancel_left₀ h0]
        · simp only [Function.comp, mul_inv, inv_inv, mul_pow])
    refine ⟨(N, Q.natDegree + 1), fun k hk => ?_⟩
    let L := ContinuousLinearMap.toSpanSingleton ℂ z
    obtain ⟨r, hr⟩ := HasFPowerSeriesAt.compContinuousLinearMap (u := L) (x := 0) (by rw [map_zero]; exact hp N)
    have e1 := hr.factorial_smul 1 k
    have e2 : ((fun y => MvPolynomial.eval (w + y) h ^ N * f (w + y)) ∘ L) = fun t => Q.eval t := by
      funext t
      rw [← hQ, hq]
      rfl
    rw [e2, ← iteratedDeriv_eq_iteratedFDeriv, w340133, Polynomial.iterate_derivative_eq_zero hk] at e1
    rw [← hP]
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply] at e1
    simpa [L, k.factorial_ne_zero, Function.comp_def] using e1
  obtain ⟨⟨N, n⟩, z, hz⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i : ℕ × ℕ => {z : d → ℂ | ∀ k, i.2 ≤ k → MvPolynomial.eval z (P i.1 k) = 0})
    (fun i => by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun k => isClosed_iInter fun _ =>
        isClosed_eq (MvPolynomial.continuous_eval _) continuous_const)
    (Set.eq_univ_of_forall fun z => Set.mem_iUnion.2 (cover z))
  have zero : ∀ k, n ≤ k → ∀ y, p N k (fun _ => y) = 0 := fun k hk y => by
    rw [hP]
    exact (AnalyticOnNhd.eval_mvPolynomial (P N k)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z)
      (Filter.Eventually.mono (mem_interior_iff_mem_nhds.1 hz) fun y hy => hy k hk) (Set.mem_univ y)
  refine ⟨N, MvPolynomial.bind₁ (fun i => MvPolynomial.X i - MvPolynomial.C (w i))
    (∑ k ∈ Finset.range n, P N k), ?_⟩
  refine (w464246 N).eqOn_of_preconnected_of_eventuallyEq (fun x _ => ev _ x) hU.isPreconnected hw ?_
  have t1 : Tendsto (fun x => x - w) (𝓝 w) (𝓝 0) := by
    simpa using (continuous_sub_right w).tendsto w
  filter_upwards [t1.eventually (hp N).eventually_hasSum] with x hx
  have := hx.unique (hasSum_sum_of_ne_finset_zero (s := Finset.range n)
    fun k hk => zero k (by simpa using hk) _)
  simp only [zero_add, add_sub_cancel, hP] at this
  rw [this, show MvPolynomial.eval x (MvPolynomial.bind₁ _ _) = _ from MvPolynomial.eval₂Hom_bind₁ _ _ _ _]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 2
  funext i
  simp

end w228282.w468798.P
