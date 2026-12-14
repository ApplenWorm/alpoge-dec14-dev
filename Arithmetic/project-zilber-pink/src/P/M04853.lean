import P.M52171

namespace w277889

open Complex MvPolynomial

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {a : MvPowerSeries σ ℂ} {F : (σ → ℂ) → ℂ}

private theorem w904677 (n : ℤ) :
    ∫ t in (0 : ℝ)..2, exp (Real.pi * I * n * t) = if n = 0 then 2 else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (Real.pi * I * n : ℂ) ≠ 0 := by simp [h, Real.pi_ne_zero]
    rw [integral_exp_mul_complex hc, show (Real.pi * I * n * (2 : ℝ) : ℂ) = n * (2 * Real.pi * I) by push_cast; ring,
      exp_int_mul_two_pi_mul_I]
    simp

private theorem w717977 (n : ℤ) (t : ℝ) : ‖exp (Real.pi * I * n * t)‖ = 1 := by
  rw [show (Real.pi * I * n * t : ℂ) = (Real.pi * n * t : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]

theorem w287655 {ι : Type} [Countable ι] {c : ι → ℂ} {n : ι → ℕ} {h : ℝ → ℂ} {m : ℝ}
    (hs : ∀ t : ℝ, HasSum (fun i => c i * exp (Real.pi * I * t) ^ n i) (h t)) (hm : ∀ t, ‖h t‖ ≤ m) {k : ℕ}
    {s : Finset ι} (hk : ∀ i, i ∈ s ↔ n i = k) : ‖∑ i ∈ s, c i‖ ≤ m := by
  have hc : Summable fun i => ‖c i‖ := summable_norm_iff.2 (by simpa using (hs 0).summable)
  have h1 (t : ℝ) : ∑' i, c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t) =
      h t * exp (Real.pi * I * (-k : ℤ) * t) := by
    refine HasSum.tsum_eq (((hs t).mul_right _).congr_fun fun i => ?_)
    rw [mul_assoc (c i), ← exp_nat_mul, ← exp_add]
    congr 2
    push_cast
    ring
  have h2 := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2))
    (F := fun i (t : ℝ) => c i * exp (Real.pi * I * ((n i : ℤ) - k : ℤ) * t))
    (fun i => (Continuous.integrableOn_Ioc (by fun_prop))) (by
      simp only [norm_mul, w717977, mul_one, MeasureTheory.integral_const, smul_eq_mul]
      exact hc.mul_left _)
  simp only [← intervalIntegral.integral_of_le (zero_le_two (α := ℝ)), h1, intervalIntegral.integral_const_mul,
    w904677, sub_eq_zero, Nat.cast_inj] at h2
  have h3 := h2.unique (hasSum_sum_of_ne_finset_zero (s := s) fun i hi => by simp [← hk, hi])
  rw [Finset.sum_congr rfl (g := fun i => c i * 2) fun i hi => by rw [ite_eq_left ((hk i).1 hi)], ← Finset.sum_mul] at h3
  have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2) (C := m)
    (f := fun t : ℝ => h t * exp (Real.pi * I * (-k : ℤ) * t)) fun t _ => by
      rw [norm_mul, w717977, mul_one]
      exact hm t
  rw [h3, norm_mul] at h4
  norm_num at h4
  exact h4

private theorem w935909.v830628 (ha : w935909 H a F) {ξ : σ → ℂ} {m : ℝ}
    (hm : ∀ t : ℝ, (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) (k : ℕ) :
    ‖∑ d ∈ (Finsupp.finite_of_degree_eq k).toFinset, MvPowerSeries.coeff d a * w759223 d ξ‖ ≤ m :=
  w287655 (n := fun d : σ →₀ ℕ => d.degree) (k := k)
    (fun t => by simpa only [w760923, mul_assoc] using ha _ (hm t).1) (fun t => (hm t).2) (by simp)

private theorem w649719 (d : σ →₀ ℕ) (ξ : σ → ℂ) :
    w759223 d ξ = d.prod fun j e => exp (Real.pi * I * ξ j) ^ e := by
  rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, w759223, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← exp_nat_mul, mul_left_comm]

theorem w935909.v500185 (ha : w935909 H a fun _ => 0) (hH : IsOpen H) (w713276 : H.Nonempty)
    (hs : ∀ ξ ∈ H, ∀ t : ℝ, (fun j => ξ j + t) ∈ H) : a = 0 := by
  classical
  obtain ⟨ξ, hξ⟩ := w713276
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hH ξ hξ
  ext e
  have h : ∑ d ∈ (Finsupp.finite_of_degree_eq e.degree).toFinset, monomial d (MvPowerSeries.coeff d a) =
      (0 : MvPolynomial σ ℂ) := by
    refine funext_set (fun j => (fun t : ℝ => exp (Real.pi * I * (ξ j + t * I))) '' Set.Ioo 0 r) (fun j => ?_)
      fun x hx => ?_
    · refine (Set.Ioo_infinite hr).image fun t _ u _ htu => ?_
      simpa [norm_exp, Real.pi_ne_zero] using congrArg norm htu
    · choose t ht hx using fun j => hx j (Set.mem_univ j)
      have hm : (fun j => ξ j + t j * I) ∈ H := hb ((dist_pi_lt_iff hr).2 fun j => by
        simpa [abs_of_pos (ht j).1] using (ht j).2)
      have h0 := ha.v830628 (m := 0) (fun u => ⟨hs _ hm u, norm_zero.le⟩) e.degree
      rw [map_zero, map_sum, ← norm_le_zero_iff]
      simpa only [eval_monomial, w649719, ← funext hx] using h0
  simpa [coeff_sum, coeff_monomial] using congrArg (fun P : MvPolynomial σ ℂ => P.coeff e) h

theorem w935909.v798563 (ha : w935909 H a F) {k : ℕ}
    (hk : ∀ d : σ →₀ ℕ, d.degree < k → MvPowerSeries.coeff d a = 0) {ξ : σ → ℂ} (hξ : ξ ∈ H) {ε m : ℝ} (hε : 0 < ε)
    (hm : ∀ t : ℂ, t.im = -ε → (fun j => ξ j + t) ∈ H ∧ ‖F fun j => ξ j + t‖ ≤ m) :
    ‖F ξ‖ ≤ m * Real.exp (-(Real.pi * ε)) ^ k / (1 - Real.exp (-(Real.pi * ε))) := by
  have h1 (n : ℕ) : ∑' d : (fun d : σ →₀ ℕ => d.degree) ⁻¹' {n}, MvPowerSeries.coeff d.1 a * w759223 d.1 ξ =
      ∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset, MvPowerSeries.coeff d a * w759223 d ξ := by
    rw [← Finset.tsum_subtype', Set.Finite.coe_toFinset]
    rfl
  have h2 := (ha ξ hξ).tsum_fiberwise fun d : σ →₀ ℕ => d.degree
  simp only [h1] at h2
  have h3 (n : ℕ) : ‖∑ d ∈ (Finsupp.finite_of_degree_eq n).toFinset, MvPowerSeries.coeff d a * w759223 d ξ‖ ≤
      m * Real.exp (-(Real.pi * ε)) ^ n := by
    have h4 := ha.v830628 (ξ := fun j => ξ j + -(ε * I)) (m := m)
      (fun t => by simpa only [add_assoc] using hm (-(ε * I) + t) (by simp)) n
    have h5 (d : σ →₀ ℕ) (hd : d ∈ (Finsupp.finite_of_degree_eq n).toFinset) :
        MvPowerSeries.coeff d a * w759223 d ξ = MvPowerSeries.coeff d a *
          w759223 d (fun j => ξ j + -(ε * I)) * exp (Real.pi * I * (ε * I)) ^ n := by
      rw [mul_assoc, ← show d.degree = n by simpa using hd, ← w760923]
      simp
    rw [Finset.sum_congr rfl h5, ← Finset.sum_mul, norm_mul, norm_pow, norm_exp]
    simpa using mul_le_mul_of_nonneg_right h4 (pow_nonneg (Real.exp_pos (-(Real.pi * ε))).le n)
  have w911673 := (hasSum_nat_add_iff' k).2 h2
  rw [Finset.sum_eq_zero fun n hn => Finset.sum_eq_zero fun d hd => by
    rw [hk d (by simpa [show d.degree = n by simpa using hd] using hn), zero_mul], sub_zero] at w911673
  refine w911673.norm_le_of_bounded ((hasSum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos Real.pi_pos hε)))).mul_left _) fun n => (h3 _).trans_eq ?_
  ring

end w277889
