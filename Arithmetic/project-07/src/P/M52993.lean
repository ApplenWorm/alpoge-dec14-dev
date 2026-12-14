module
public import P.M58948

@[expose] public section

namespace w387988

open UpperHalfPlane Complex Real Filter Topology
open scoped MatrixGroups Manifold

private noncomputable def w777033 (τ : ℍ) (w : ℂ) (w183657 : ℕ × ℕ) : ℂ :=
  ((w183657.2 + 1 : ℕ) : ℂ) *
    (cexp (2 * π * Complex.I * w) ^ (w183657.2 + 1) +
      (cexp (2 * π * Complex.I * w))⁻¹ ^ (w183657.2 + 1) - 2) *
    cexp (2 * π * Complex.I * τ) ^ ((w183657.1 + 1) * (w183657.2 + 1))

private noncomputable def w002258 (τ : ℍ) (w : ℂ) : ℂ :=
  -(4 * (π : ℂ) ^ 2) * (1 / 12 +
    cexp (2 * π * Complex.I * w) / (1 - cexp (2 * π * Complex.I * w)) ^ 2 +
    ∑' w183657 : ℕ × ℕ, w777033 τ w w183657)

private lemma w591389 (w : ℂ) :
    ‖cexp (2 * π * Complex.I * w)‖ = Real.exp (-(2 * π * w.im)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

private noncomputable def w633093 (τ : ℍ) (w183657 : ℕ × ℕ) : ℝ :=
  Real.exp (-(2 * π * τ.im)) ^ w183657.1 *
    (4 * ((w183657.2 + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (w183657.2 + 1))

private lemma w415383 (τ : ℍ) : Summable (w633093 τ) := by
  have hτ := τ.im_pos
  have hr : Real.exp (-(2 * π * τ.im)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos (mul_pos two_pos pi_pos) hτ))
  have hs : ‖Real.exp (-(π * τ.im))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_lt_exp.2 (neg_neg_of_pos (mul_pos pi_pos hτ))
  have hf := summable_geometric_of_lt_one (Real.exp_pos _).le hr
  have hg :
      Summable (fun k : ℕ => 4 * ((k + 1 : ℕ) : ℝ) * Real.exp (-(π * τ.im)) ^ (k + 1)) := by
    have h :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * Real.exp (-(π * τ.im)) ^ n) 1).2
        (summable_pow_mul_geometric_of_norm_lt_one 1 hs)
    refine (h.mul_left 4).congr fun k => ?_
    push_cast
    ring
  have h := Summable.mul_of_nonneg hf hg (fun _ => pow_nonneg (Real.exp_pos _).le _)
    (fun _ => by positivity)
  exact h

private lemma w701378 (τ : ℍ) (w : ℂ) (h0 : 0 ≤ w.im) (h1 : w.im ≤ τ.im / 2)
    (w183657 : ℕ × ℕ) : ‖w777033 τ w w183657‖ ≤ w633093 τ w183657 := by
  obtain ⟨n, k⟩ := w183657
  have hτ := τ.im_pos
  have hu : ‖cexp (2 * π * Complex.I * w)‖ ≤ 1 := by
    rw [w591389, ← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hui : ‖(cexp (2 * π * Complex.I * w))⁻¹‖ ≤ Real.exp (π * τ.im) := by
    rw [norm_inv, w591389, ← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hE : 1 ≤ Real.exp (π * τ.im) := Real.one_le_exp (mul_pos pi_pos hτ).le
  have hq : ‖cexp (2 * π * Complex.I * τ)‖ = Real.exp (-(2 * π * τ.im)) := by
    rw [w591389, UpperHalfPlane.coe_im]
  have hr0 : 0 ≤ Real.exp (-(2 * π * τ.im)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * π * τ.im)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.2 (by nlinarith [pi_pos])
  have hmid :
      ‖cexp (2 * π * Complex.I * w) ^ (k + 1) + (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ ≤
        4 * Real.exp (π * τ.im) ^ (k + 1) := by
    have w860464 := pow_le_one₀ (norm_nonneg _) hu (n := k + 1)
    have h2' := pow_le_pow_left₀ (norm_nonneg _) hui (k + 1)
    have w977972 := one_le_pow₀ hE (n := k + 1)
    calc _ ≤ ‖cexp (2 * π * Complex.I * w) ^ (k + 1)‖ +
          ‖(cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1)‖ + ‖(2 : ℂ)‖ :=
          (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ 4 * Real.exp (π * τ.im) ^ (k + 1) := by
          rw [norm_pow, norm_pow, Complex.norm_ofNat]
          linarith
  have hs : Real.exp (-(π * τ.im)) = Real.exp (π * τ.im) * Real.exp (-(2 * π * τ.im)) := by
    rw [← Real.exp_add]
    ring_nf
  have w462571 : Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1)) ≤
      Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n := by
    rw [show (n + 1) * (k + 1) = (k + 1) + n * (k + 1) by ring, pow_add]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr0 hr1 (Nat.le_mul_of_pos_right n k.succ_pos)) (pow_nonneg hr0 _)
  simp only [w777033, norm_mul, norm_pow, hq, Complex.norm_natCast]
  calc ((k + 1 : ℕ) : ℝ) * ‖cexp (2 * π * Complex.I * w) ^ (k + 1) +
        (cexp (2 * π * Complex.I * w))⁻¹ ^ (k + 1) - 2‖ *
          Real.exp (-(2 * π * τ.im)) ^ ((n + 1) * (k + 1))
      ≤ ((k + 1 : ℕ) : ℝ) * (4 * Real.exp (π * τ.im) ^ (k + 1)) *
        (Real.exp (-(2 * π * τ.im)) ^ (k + 1) * Real.exp (-(2 * π * τ.im)) ^ n) := by
        gcongr
    _ = w633093 τ (n, k) := by
        rw [w633093, hs, mul_pow]
        ring

private lemma w844120 (τ : ℍ) (w183657 : ℕ × ℕ) : Continuous fun w => w777033 τ w w183657 := by
  have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
  have hi : Continuous fun w : ℂ => (cexp (2 * π * Complex.I * w))⁻¹ :=
    hu.inv₀ fun _ => Complex.exp_ne_zero _
  exact (continuous_const.mul (((hu.pow _).add (hi.pow _)).sub continuous_const)).mul
    continuous_const

theorem w238487 (τ : ℍ) (z : ℂ) (h0 : 0 ≤ z.im) (h1 : z.im < τ.im)
    (hz : ∀ n : ℤ, z ≠ n) :
    Summable (fun w183657 : ℕ × ℕ => ((w183657.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (w183657.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (w183657.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((w183657.1 + 1) * (w183657.2 + 1))) ∧
    (w177084 τ).weierstrassP z = -(4 * (π : ℂ) ^ 2) * (1 / 12 +
      cexp (2 * π * Complex.I * z) / (1 - cexp (2 * π * Complex.I * z)) ^ 2 +
      ∑' w183657 : ℕ × ℕ, ((w183657.2 + 1 : ℕ) : ℂ) *
        (cexp (2 * π * Complex.I * z) ^ (w183657.2 + 1) +
          (cexp (2 * π * Complex.I * z))⁻¹ ^ (w183657.2 + 1) - 2) *
        cexp (2 * π * Complex.I * τ) ^ ((w183657.1 + 1) * (w183657.2 + 1))) := by
  rcases h0.lt_or_eq with hpos | w579418
  · exact w749470 τ z hpos h1
  have hτ := τ.im_pos
  refine ⟨(w415383 τ).of_norm_bounded
    (w701378 τ z h0 (by rw [← w579418]; positivity)), ?_⟩
  have w811480 : z ∉ (w177084 τ).lattice := by
    intro hm
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hm
    have w588651 := congrArg Complex.im hmn
    have hn : (n : ℝ) * τ.im = 0 := by simpa [w177084, ← w579418] using w588651
    have hn' : n = 0 := by exact_mod_cast (mul_eq_zero.1 hn).resolve_right hτ.ne'
    subst hn'
    exact hz m (by simpa [w177084] using hmn.symm)
  have hu1 : cexp (2 * π * Complex.I * z) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    apply hz n
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  have w588651 : ∀ t : ℝ, (z + (t : ℂ) * Complex.I).im = t := fun t => by simp [← w579418]
  have hw : Tendsto (fun t : ℝ => z + (t : ℂ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have w000881 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 (τ.im / 2) := Ioc_mem_nhdsGT (half_pos hτ)
  have hP : Tendsto (fun t : ℝ => (w177084 τ).weierstrassP (z + (t : ℂ) * Complex.I)) (𝓝[>] 0)
      (𝓝 ((w177084 τ).weierstrassP z)) :=
    ((w177084 τ).differentiableOn_weierstrassP.continuousOn.continuousAt
      ((w177084 τ).isClosed_lattice.isOpen_compl.mem_nhds w811480)).tendsto.comp hw
  have hF :
      Tendsto (fun t : ℝ => w002258 τ (z + (t : ℂ) * Complex.I)) (𝓝[>] 0) (𝓝 (w002258 τ z)) := by
    have hu : Continuous fun w : ℂ => cexp (2 * π * Complex.I * w) := by fun_prop
    have h2 : ContinuousAt (fun w : ℂ => cexp (2 * π * Complex.I * w) /
        (1 - cexp (2 * π * Complex.I * w)) ^ 2) z :=
      hu.continuousAt.div ((continuous_const.sub hu).pow 2).continuousAt
        (pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hu1)))
    have h3 : Tendsto (fun t : ℝ => ∑' w183657, w777033 τ (z + (t : ℂ) * Complex.I) w183657) (𝓝[>] 0)
        (𝓝 (∑' w183657, w777033 τ z w183657)) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun (t : ℝ) (w183657 : ℕ × ℕ) => w777033 τ (z + (t : ℂ) * Complex.I) w183657)
        (w415383 τ)
        (fun w183657 => ((w844120 τ w183657).tendsto z).comp hw) ?_
      filter_upwards [w000881] with t ht w183657
      exact w701378 τ (z + (t : ℂ) * Complex.I) (by rw [w588651]; exact ht.1.le)
        (by rw [w588651]; exact ht.2) w183657
    exact ((tendsto_const_nhds.add (h2.tendsto.comp hw)).add h3).const_mul _
  refine tendsto_nhds_unique hP (hF.congr' ?_)
  filter_upwards [w000881] with t ht
  exact ((w749470 τ _ (by rw [w588651]; exact ht.1)
    (by rw [w588651]; linarith [ht.2])).2).symm

end w387988
