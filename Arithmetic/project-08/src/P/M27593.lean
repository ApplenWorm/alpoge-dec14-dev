module
public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace w387988.w875162.w968873

open PeriodPair Filter Topology Complex

variable (L : PeriodPair)

theorem w648227 (x : ℂ) (hx : x ∉ L.lattice) :
    deriv L.derivWeierstrassP x = 6 * L.sumInvPow x 4 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp L.isClosed_lattice.isOpen_compl x hx
  have w819663 : HasFPowerSeriesAt L.weierstrassP (L.weierstrassPSeries x) x :=
    (L.hasFPowerSeriesOnBall_weierstrassP x (ε / 2).toNNReal (by simpa using half_pos hε)
      ((Metric.closedBall_subset_ball (by rw [Real.coe_toNNReal _ (half_pos hε).le]; linarith)).trans
        hball)).hasFPowerSeriesAt
  have h := congr($((L.analyticOnNhd_weierstrassP x hx).hasFPowerSeriesAt.eq_formalMultilinearSeries
    w819663).coeff 2)
  simp [weierstrassPSeries, iteratedDeriv_succ, Nat.factorial] at h
  linear_combination 2 * h

theorem w696136 (r : ℕ) (hr : 1 ≤ r) : r ^ 3 * 8 ≤ 8 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih =>
    have h1 : r + 1 ≤ 2 * r := by omega
    have h2 := Nat.pow_le_pow_left h1 3
    calc (r + 1) ^ 3 * 8 ≤ (2 * r) ^ 3 * 8 := Nat.mul_le_mul_right 8 h2
      _ = r ^ 3 * 8 * 8 := by ring
      _ ≤ 8 ^ r * 8 := Nat.mul_le_mul_right 8 ih
      _ = 8 ^ (r + 1) := by ring

theorem w937573 (q : ℂ) (hq : ‖q‖ ≤ 1 / 20) :
    ‖∑' r : ℕ, (r : ℂ) ^ 3 * q ^ r‖ ≤ 5 / 3 * ‖q‖ := by
  set y := ‖q‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg q
  have hlt : 8 * y < 1 := by linarith
  have hg : HasSum (fun r : ℕ => (8 * y) ^ r / 8 - if r = 0 then 1 / 8 else 0)
      ((1 - 8 * y)⁻¹ / 8 - 1 / 8) :=
    ((hasSum_geometric_of_lt_one (by positivity) hlt).div_const 8).sub (hasSum_ite_eq 0 (1 / 8 : ℝ))
  refine (tsum_of_norm_bounded hg fun r => ?_).trans ?_
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · have w376869 : ((r : ℝ) ^ 3 * 8) ≤ 8 ^ r := by exact_mod_cast w696136 r hr
      have hyr : 0 ≤ y ^ r := pow_nonneg hy0 r
      simp only [hr.ne', ↓reduceIte, sub_zero]
      rw [norm_mul, norm_pow, norm_pow, ← hy, Complex.norm_natCast, mul_pow]
      nlinarith
  · have hpos : 0 < 1 - 8 * y := by linarith
    have hz : (1 - 8 * y)⁻¹ * (1 - 8 * y) = 1 := inv_mul_cancel₀ hpos.ne'
    have w333658 : 0 ≤ (1 - 8 * y)⁻¹ := inv_nonneg.mpr hpos.le
    nlinarith

theorem w945442 (w : ℂ) (hw : 0 < w.im) (hs : Real.exp (-(2 * Real.pi * w.im)) ≤ 1 / 20) :
    ‖∑' m : ℤ, (((m : ℂ) + w) ^ 4)⁻¹‖ ≤ 40 / 9 * Real.pi ^ 4 * Real.exp (-(2 * Real.pi * w.im)) := by
  have w759487 := EisensteinSeries.qExpansion_identity (k := 3) (by norm_num) ⟨w, hw⟩
  have hcoe : ((⟨w, hw⟩ : UpperHalfPlane) : ℂ) = w := rfl
  rw [hcoe] at w759487
  have w908846 : ∑' m : ℤ, (((m : ℂ) + w) ^ 4)⁻¹ = ∑' n : ℤ, 1 / (w + n) ^ (3 + 1) := by
    congr 1
    funext m
    rw [one_div, add_comm]
  have hq : ‖cexp (2 * Real.pi * I * w)‖ = Real.exp (-(2 * Real.pi * w.im)) := by
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.mul_im]
  rw [w908846, w759487, norm_mul]
  have hc : ‖(-2 * (Real.pi : ℂ) * I) ^ (3 + 1) / ((3 : ℕ).factorial : ℂ)‖ = 8 / 3 * Real.pi ^ 4 := by
    rw [norm_div, norm_pow]
    simp [Nat.factorial, abs_of_pos Real.pi_pos]
    ring
  rw [hc]
  have hb := w937573 (cexp (2 * Real.pi * I * w)) (by rw [hq]; exact hs)
  rw [hq] at hb
  have hp : 0 ≤ 8 / 3 * Real.pi ^ 4 := by positivity
  calc 8 / 3 * Real.pi ^ 4 * ‖∑' n : ℕ, (n : ℂ) ^ 3 * cexp (2 * Real.pi * I * w) ^ n‖
      ≤ 8 / 3 * Real.pi ^ 4 * (5 / 3 * Real.exp (-(2 * Real.pi * w.im))) :=
        mul_le_mul_of_nonneg_left hb hp
    _ = 40 / 9 * Real.pi ^ 4 * Real.exp (-(2 * Real.pi * w.im)) := by ring

theorem w529696 (w : ℂ) (hw : w.im ≠ 0) (hs : Real.exp (-(2 * Real.pi * |w.im|)) ≤ 1 / 20) :
    ‖∑' m : ℤ, (((m : ℂ) + w) ^ 4)⁻¹‖ ≤ 40 / 9 * Real.pi ^ 4 * Real.exp (-(2 * Real.pi * |w.im|)) := by
  rcases hw.lt_or_gt with hneg | hpos
  · have w702202 : ∑' m : ℤ, (((m : ℂ) + w) ^ 4)⁻¹ = ∑' m : ℤ, (((m : ℂ) + -w) ^ 4)⁻¹ := by
      rw [← (Equiv.neg ℤ).tsum_eq]
      congr 1
      funext m
      simp only [Equiv.neg_apply, Int.cast_neg]
      ring
    rw [w702202]
    have w588651 : (-w).im = |w.im| := by rw [Complex.neg_im, abs_of_neg hneg]
    rw [← w588651] at hs ⊢
    exact w945442 (-w) (by rw [w588651]; exact abs_pos.mpr hneg.ne) hs
  · rw [abs_of_pos hpos] at hs ⊢
    exact w945442 w hpos hs

theorem w249278 : Real.exp (-Real.pi) ≤ 1 / 20 := by
  have h1 := Real.exp_one_gt_d9
  have h3 : (20 : ℝ) ≤ Real.exp 3 := by
    have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [this]
    have h2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num : (3 : ℕ) ≠ 0)
    norm_num at h2
    linarith
  have h4 : Real.exp 3 ≤ Real.exp Real.pi := Real.exp_le_exp.mpr Real.pi_gt_three.le
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (h3.trans h4)

theorem w258167 (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℤ => Real.exp (-(2 * Real.pi * (|(n : ℝ) - 1 / 2| * t))))
      (2 * (Real.exp (-(Real.pi * t)) * (1 - Real.exp (-(2 * Real.pi * t)))⁻¹)) := by
  have hr0 : 0 ≤ Real.exp (-(2 * Real.pi * t)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(2 * Real.pi * t)) < 1 := by
    rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have w702938 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (Real.exp (-(Real.pi * t)))
  have w220495 : ∀ n : ℕ, Real.exp (-(Real.pi * t)) * Real.exp (-(2 * Real.pi * t)) ^ n =
      Real.exp (-(2 * Real.pi * (((n : ℝ) + 1 / 2) * t))) := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  rw [← (Equiv.addRight (1 : ℤ)).hasSum_iff]
  set S := Real.exp (-(Real.pi * t)) * (1 - Real.exp (-(2 * Real.pi * t)))⁻¹
  set f := (fun n : ℤ => Real.exp (-(2 * Real.pi * (|(n : ℝ) - 1 / 2| * t)))) ∘ (Equiv.addRight (1 : ℤ))
  rw [show 2 * S = S + S by ring]
  refine HasSum.of_nat_of_neg_add_one (f := f) ?_ ?_
  · convert w702938 using 1
    funext n
    rw [w220495]
    simp only [f, Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_natCast, Int.cast_one]
    congr 3
    rw [abs_of_nonneg (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
    ring
  · convert w702938 using 1
    funext n
    rw [w220495]
    simp only [f, Function.comp_apply, Equiv.coe_addRight, Int.cast_add, Int.cast_neg, Int.cast_natCast,
      Int.cast_one]
    congr 3
    rw [abs_of_nonpos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])]
    ring

theorem w383863 (n : ℤ) : 1 / 2 ≤ |(n : ℝ) - 1 / 2| := by
  rcases le_or_gt 1 n with h | h
  · have h' : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have h' : (n : ℝ) ≤ 0 := by exact_mod_cast (Int.lt_add_one_iff.mp h)
    rw [abs_of_neg (by linarith)]
    linarith

theorem w820879 (ht : 1 ≤ |(L.ω₂ / L.ω₁).im|) :
    ‖L.sumInvPow (L.ω₂ / 2) 4‖ ≤ (‖L.ω₁‖ ^ 4)⁻¹ * (40 / 9 * Real.pi ^ 4) *
      (2 * (Real.exp (-(Real.pi * |(L.ω₂ / L.ω₁).im|)) *
        (1 - Real.exp (-(2 * Real.pi * |(L.ω₂ / L.ω₁).im|)))⁻¹)) := by
  set τ := L.ω₂ / L.ω₁ with hτ
  set t := |τ.im| with w709570
  have hω₁ : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  set x := L.ω₂ / 2 with hx
  let e : ℤ × ℤ ≃ L.lattice := (Equiv.prodComm ℤ ℤ).trans L.latticeEquivProd.symm.toEquiv
  have hF : HasSum (fun p : ℤ × ℤ => ((((p.2 : ℂ) * L.ω₁ + p.1 * L.ω₂) - x) ^ 4)⁻¹)
      (L.sumInvPow x 4) := by
    have := (e.hasSum_iff).mpr (L.hasSum_sumInvPow x (by norm_num : 2 < 4))
    convert this using 2 with p
    simp only [Function.comp_apply, e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.fst_swap,
      Prod.snd_swap, LinearEquiv.coe_toEquiv, latticeEquiv_symm_apply]
  have w908846 : ∀ n : ℤ, ∑' m : ℤ, ((((m : ℂ) * L.ω₁ + n * L.ω₂) - x) ^ 4)⁻¹ =
      (L.ω₁ ^ 4)⁻¹ * ∑' m : ℤ, (((m : ℂ) + ((n : ℂ) - 1 / 2) * τ) ^ 4)⁻¹ := by
    intro n
    rw [← tsum_mul_left]
    congr 1
    funext m
    have : (m : ℂ) * L.ω₁ + n * L.ω₂ - x = L.ω₁ * ((m : ℂ) + ((n : ℂ) - 1 / 2) * τ) := by
      rw [hx, hτ]
      field_simp
      ring
    rw [this, mul_pow, mul_inv]
  have hsum : HasSum (fun n : ℤ => ∑' m : ℤ, ((((m : ℂ) * L.ω₁ + n * L.ω₂) - x) ^ 4)⁻¹)
      (L.sumInvPow x 4) :=
    hF.prod_fiberwise fun n => (hF.summable.prod_factor n).hasSum
  have w217079 : 0 < t := by linarith
  rw [← hsum.tsum_eq]
  refine tsum_of_norm_bounded ((w258167 t w217079).mul_left ((‖L.ω₁‖ ^ 4)⁻¹ * (40 / 9 * Real.pi ^ 4)))
    fun n => ?_
  rw [w908846 n, norm_mul, norm_inv, norm_pow, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have w588651 : (((n : ℂ) - 1 / 2) * τ).im = ((n : ℝ) - 1 / 2) * τ.im := by
    simp [Complex.mul_im]
  have habs : |(((n : ℂ) - 1 / 2) * τ).im| = |(n : ℝ) - 1 / 2| * t := by rw [w588651, abs_mul]
  have w112245 := w383863 n
  have w713276 : (((n : ℂ) - 1 / 2) * τ).im ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    nlinarith
  have hs : Real.exp (-(2 * Real.pi * |(((n : ℂ) - 1 / 2) * τ).im|)) ≤ 1 / 20 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) w249278
    rw [habs]
    have w728137 : 1 / 2 ≤ |(n : ℝ) - 1 / 2| * t := by nlinarith
    have := mul_le_mul_of_nonneg_left w728137 Real.pi_pos.le
    linarith
  have := w529696 _ w713276 hs
  rwa [habs] at this

end w387988.w875162.w968873
