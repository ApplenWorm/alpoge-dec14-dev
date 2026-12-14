module
public import P.M09017

@[expose] public section

namespace w387988

open UpperHalfPlane Filter Topology Function Matrix
open scoped MatrixGroups ModularForm

private lemma w027847 (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ)
    (ha : ∀ τ : ℍ, Summable fun m ↦ a m * Periodic.qParam h τ ^ m) :
    Tendsto (fun τ : ℍ ↦ ∑' m, a m * Periodic.qParam h τ ^ m) atImInfty (𝓝 (a 0)) := by
  set r := ‖Periodic.qParam h (UpperHalfPlane.I : ℂ)‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (Periodic.qParam_ne_zero _)
  obtain ⟨C, hC⟩ := ((ha UpperHalfPlane.I).tendsto_atTop_zero.norm).bddAbove_range
  have w906346 : ∀ m, ‖a m‖ * r ^ m ≤ C := fun m ↦ by
    have := hC ⟨m, rfl⟩
    simpa [norm_mul, norm_pow, hr] using this
  have hlim : ∑' m, a m * (0 : ℂ) ^ m = a 0 := by
    rw [tsum_eq_single 0]
    · simp
    · intro m hm
      simp [hm]
  rw [← hlim]
  refine tendsto_tsum_of_dominated_convergence (bound := fun m ↦ C * (1 / 2 : ℝ) ^ m) ?_ ?_ ?_
  · exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
  · intro m
    exact tendsto_const_nhds.mul
      (((continuous_pow m).tendsto 0).comp (qParam_tendsto_atImInfty hh))
  · have hq := (qParam_tendsto_atImInfty hh).eventually
      (Metric.ball_mem_nhds (0 : ℂ) (half_pos hr0))
    filter_upwards [hq] with τ hτ m
    rw [dist_zero_right] at hτ
    rw [norm_mul, norm_pow]
    calc ‖a m‖ * ‖Periodic.qParam h τ‖ ^ m ≤ ‖a m‖ * (r / 2) ^ m := by gcongr
      _ = ‖a m‖ * r ^ m * (1 / 2) ^ m := by rw [div_eq_mul_one_div r, mul_pow]; ring
      _ ≤ C * (1 / 2) ^ m := by gcongr; exact w906346 m

private lemma w365061 (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (j : ℕ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hz : ∀ m < j, a m = 0) :
    Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ j) atImInfty (𝓝 (a j)) := by
  have key : ∀ τ : ℍ, HasSum (fun m ↦ a (m + j) * Periodic.qParam h τ ^ m)
      (F τ / Periodic.qParam h τ ^ j) := by
    intro τ
    have hq : Periodic.qParam h τ ^ j ≠ 0 := pow_ne_zero _ (Periodic.qParam_ne_zero _)
    have h1 := (hasSum_nat_add_iff' j).mpr (hF τ)
    have h0 : ∑ i ∈ Finset.range j, a i * Periodic.qParam h τ ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hz i (Finset.mem_range.mp hi), zero_mul]
    rw [h0, sub_zero] at h1
    convert h1.div_const (Periodic.qParam h τ ^ j) using 1
    funext m
    rw [pow_add]
    field_simp
  have := w027847 h hh (fun m ↦ a (m + j)) (fun τ ↦ (key τ).summable)
  simpa using this.congr fun τ ↦ (key τ).tsum_eq

private lemma w080737 (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ) (F : ℍ → ℂ) (t : ℕ) (L : ℂ)
    (hF : ∀ τ : ℍ, HasSum (fun m ↦ a m * Periodic.qParam h τ ^ m) (F τ))
    (hL : Tendsto (fun τ : ℍ ↦ F τ / Periodic.qParam h τ ^ t) atImInfty (𝓝 L)) :
    (∀ m < t, a m = 0) ∧ a t = L := by
  have w800715 : ∀ m < t, a m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm
      have h1 := w365061 h hh a F m hF fun i hi ↦ ih i hi (hi.trans hm)
      have h2 : Tendsto (fun τ : ℍ ↦ Periodic.qParam h τ ^ (t - m) *
          (F τ / Periodic.qParam h τ ^ t)) atImInfty (𝓝 (0 ^ (t - m) * L)) :=
        ((qParam_tendsto_atImInfty hh).pow (t - m)).mul hL
      rw [zero_pow (by omega), zero_mul] at h2
      refine tendsto_nhds_unique h1 (h2.congr fun τ ↦ ?_)
      have hq := Periodic.qParam_ne_zero (h := h) (τ : ℂ)
      have e : Periodic.qParam h τ ^ t =
          Periodic.qParam h τ ^ (t - m) * Periodic.qParam h τ ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm.le]
      rw [e]
      field_simp
  exact ⟨w800715, tendsto_nhds_unique (w365061 h hh a F t hF w800715) hL⟩

private lemma w010093 :
    Tendsto (fun τ : ℍ ↦ ∏' n : ℕ, (1 - ModularForm.eta_q n τ)) atImInfty (𝓝 1) := by
  have w292293 : Tendsto (fun q : ℂ ↦ ∏' (n : ℕ), (1 - q ^ (n + 1))) (𝓝 0) (𝓝 1) := by
    have := tendsto_tprod_one_add_of_dominated_convergence (𝓕 := 𝓝 0) (g := 0)
      (f := fun (q : ℂ) (n : ℕ) ↦ -q ^ (n + 1)) (bound := fun n ↦ (1 / 2 : ℝ) ^ (n + 1))
    simp only [Pi.zero_apply, norm_neg, norm_pow, add_zero, tprod_one] at this
    simp_rw [sub_eq_add_neg]
    refine this
      (by simpa only [pow_succ'] using (summable_geometric_of_abs_lt_one (by norm_num)).mul_left _)
      (fun k ↦ by simpa using ((continuous_pow (M := ℂ) (k + 1)).tendsto 0).neg) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq k
    exact pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp hq).le _
  exact w292293.comp (qParam_tendsto_atImInfty zero_lt_one)

private lemma w301216 (p n s t : ℕ) (hp : p ≠ 0) (ht : n + p * s = 24 * t) (τ : ℂ) :
    Periodic.qParam (24 * p) τ ^ n * Periodic.qParam 24 τ ^ s = Periodic.qParam p τ ^ t := by
  simp only [Periodic.qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hc : (n : ℂ) + p * s = 24 * t := by exact_mod_cast ht
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  linear_combination τ * hc

theorem w111852 : w007891 := by
  intro p n s k _ κ ρ S γ w245098 hp w139591 w997474 w162760
  have hpp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have w777271 : 24 ∣ n + p * s := by
    obtain ⟨hn, w376869, hs⟩ := w139591
    rcases hs with ⟨h3, rfl, rfl⟩ | ⟨h3, rfl, rfl⟩ <;> omega
  obtain ⟨t, ht⟩ := w777271
  have w996400 : (n + p * s) / 24 = t := by omega
  rw [w996400]
  choose a b hab w055743 using (w245098 p n s k κ ρ hp w139591 w997474 w162760).2
  have w639332 : ∀ y, (∀ m < t, (a y m : ℂ) = 0) ∧ (a y t : ℂ) = w267104 n κ y := by
    intro y
    refine w080737 p hp0 (fun m ↦ (a y m : ℂ)) (fun τ ↦ w349535 κ s τ y) t _
      (fun τ ↦ (hab y τ).1) ?_
    have hb := w365061 p hp0 (fun m ↦ (b y m : ℂ))
      (fun τ ↦ w453003 κ τ y / Periodic.qParam (24 * p) τ ^ n) 0 (fun τ ↦ (hab y τ).2)
      (fun m hm ↦ absurd hm (Nat.not_lt_zero m))
    simp only [pow_zero, div_one] at hb
    have hlim := hb.mul (w010093.pow s)
    have w107972 : ((b y 0 : ℤ) : ℂ) * 1 ^ s = ((w267104 n κ y : ℤ) : ℂ) := by
      rw [one_pow, mul_one, w055743 y]
      rfl
    rw [w107972] at hlim
    refine hlim.congr fun τ ↦ ?_
    have hq := Periodic.qParam_ne_zero (h := (24 * p : ℝ)) (τ : ℂ)
    have hq' := Periodic.qParam_ne_zero (h := (24 : ℝ)) (τ : ℂ)
    rw [w349535, ModularForm.eta, ← w301216 p n s t hpp.ne_zero ht, mul_pow]
    field_simp
  refine ⟨fun m x ↦ ∑ h ∈ S, ∑ y, (∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ), ?_, ?_, ?_, ?_⟩
  · intro τ x
    have := hasSum_sum fun h (_ : h ∈ S) ↦ hasSum_sum fun y (_ : y ∈ Finset.univ) ↦
      (hab y τ).1.mul_left (∏ i, ρ (h * γ) (x i) (y i))
    unfold w849359
    convert this using 1
    funext m
    simp only [Finset.sum_mul, mul_assoc]
  · intro m x
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun h _ ↦ ?_
    rw [Finset.mul_sum]
    refine Subring.sum_mem _ fun y _ ↦ ?_
    have e : (p : ℂ) ^ 6 * ((∏ i, ρ (h * γ) (x i) (y i)) * (a y m : ℂ)) =
        (∏ i, ((p : ℂ) ^ 2 * ρ (h * γ) (x i) (y i))) * (a y m : ℂ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [e]
    exact Subring.mul_mem _ (Subring.prod_mem _ fun i _ ↦ w162760.2.1 _ _ _)
      (intCast_mem _ _)
  · intro m x hm
    exact Finset.sum_eq_zero fun h _ ↦ Finset.sum_eq_zero fun y _ ↦ by
      rw [(w639332 y).1 m hm, mul_zero]
  · intro x
    exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun y _ ↦ by rw [(w639332 y).2]

end w387988
