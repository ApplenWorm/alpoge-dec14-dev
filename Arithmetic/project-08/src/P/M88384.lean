module
public import P.M69478

namespace w439130.v262029.v131027

open Real UpperHalfPlane ModularForm

private theorem w920583 {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have h0 := τ.im_pos
  nlinarith

private theorem w460795 {a : ℝ} (ha : 0 < a) :
    Summable fun n : ℤ => rexp (-π * a * (n : ℝ) ^ 2) := by
  have := summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0
  simpa [mul_assoc] using this

private theorem w249278 : rexp (-π) ≤ 1 / 6 := by
  have h := quadratic_le_exp_of_nonneg pi_pos.le
  have h3 := pi_gt_three
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  nlinarith

private theorem w953968 : ∑' n : ℤ, rexp (-π * 1 * (n : ℝ) ^ 2) ≤ 7 / 5 := by
  have hI : (0 : ℝ) < Complex.I.im := by simp
  have h := norm_jacobiTheta_sub_one_le hI
  have heq : jacobiTheta Complex.I = ((∑' n : ℤ, rexp (-π * 1 * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [jacobiTheta, Complex.ofReal_tsum]
    congr 1
    ext n
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [heq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [Complex.I_im] at h
  have hr : rexp (-π * 1) ≤ 1 / 6 := by rw [mul_one]; exact w249278
  have hr0 := (exp_pos (-π * 1)).le
  have h1 : 2 / (1 - rexp (-π * 1)) * rexp (-π * 1) ≤ 2 / 5 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    linarith
  linarith [le_abs_self (∑' n : ℤ, rexp (-π * 1 * (n : ℝ) ^ 2) - 1)]

private theorem w126193 {b : ℝ} (hb : 1 ≤ b) :
    ∑' n : ℤ, rexp (-π * b * (n : ℝ) ^ 2) ≤ 7 / 5 := by
  refine le_trans ?_ w953968
  refine Summable.tsum_le_tsum (fun n => ?_) (w460795 (by linarith)) (w460795 one_pos)
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (mul_nonneg pi_pos.le (sub_nonneg.mpr hb)) (sq_nonneg (n : ℝ))]

private theorem w534781 {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, rexp (-π * a * (n : ℝ) ^ 2)) ^ 2 ≤ 49 / 25 * max 1 a⁻¹ := by
  have hS0 : 0 ≤ ∑' n : ℤ, rexp (-π * a * (n : ℝ) ^ 2) := tsum_nonneg fun _ => (exp_pos _).le
  have hmax : (1 : ℝ) ≤ max 1 a⁻¹ := le_max_left _ _
  rcases le_or_gt 1 a with h1 | h1
  · have := w126193 h1
    nlinarith
  · rw [Real.tsum_exp_neg_mul_int_sq ha]
    have hb : 1 ≤ a⁻¹ := by rw [le_inv_comm₀ one_pos ha]; simpa using h1.le
    have hT := w126193 hb
    have hT' : ∑' n : ℤ, rexp (-π / a * (n : ℝ) ^ 2) = ∑' n : ℤ, rexp (-π * a⁻¹ * (n : ℝ) ^ 2) := by
      simp only [div_eq_mul_inv]
    have w404670 : 0 ≤ ∑' n : ℤ, rexp (-π * a⁻¹ * (n : ℝ) ^ 2) := tsum_nonneg fun _ => (exp_pos _).le
    have hsq : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
      norm_num
    rw [hT', mul_pow, div_pow, hsq, one_pow]
    have hinv : a⁻¹ ≤ max 1 a⁻¹ := le_max_right _ _
    have w227713 : (∑' n : ℤ, rexp (-π * a⁻¹ * (n : ℝ) ^ 2)) ^ 2 ≤ 49 / 25 := by nlinarith
    rw [one_div]
    have ha' : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
    nlinarith [mul_le_mul_of_nonneg_left w227713 ha']

private noncomputable def w808314 (a : ℝ) (n : ℤ) : ℝ := rexp (-π * a * (n : ℝ) ^ 2)

private def w805700 : (Fin 3 → ℤ) ≃ ℤ × (ℤ × ℤ) :=
  { toFun := fun v => (v 0, v 1, v 2)
    invFun := fun t => ![t.1, t.2.1, t.2.2]
    left_inv := fun v => by ext i; fin_cases i <;> rfl
    right_inv := fun _ => rfl }

private theorem w938544 {a : ℝ} (ha : 0 < a) :
    HasSum (fun v : Fin 3 → ℤ => w808314 a (v 0) * (w808314 a (v 1) * w808314 a (v 2)))
      ((∑' n, w808314 a n) * ((∑' n, w808314 a n) * ∑' n, w808314 a n)) := by
  have hgs : Summable (w808314 a) := w460795 ha
  have hgn : Summable fun n => ‖w808314 a n‖ := hgs.abs
  have h2n : Summable fun t : ℤ × ℤ => ‖w808314 a t.1 * w808314 a t.2‖ :=
    Summable.mul_norm hgn hgn
  have h2 : HasSum (fun t : ℤ × ℤ => w808314 a t.1 * w808314 a t.2)
      ((∑' n, w808314 a n) * ∑' n, w808314 a n) :=
    hgs.hasSum.mul hgs.hasSum (summable_mul_of_summable_norm hgn hgn)
  have h3 : HasSum (fun t : ℤ × (ℤ × ℤ) => w808314 a t.1 * (w808314 a t.2.1 * w808314 a t.2.2))
      ((∑' n, w808314 a n) * ((∑' n, w808314 a n) * ∑' n, w808314 a n)) :=
    hgs.hasSum.mul h2 (summable_mul_of_summable_norm (f := w808314 a)
      (g := fun t : ℤ × ℤ => w808314 a t.1 * w808314 a t.2) hgn h2n)
  exact (w805700.hasSum_iff
    (f := fun t : ℤ × (ℤ × ℤ) => w808314 a t.1 * (w808314 a t.2.1 * w808314 a t.2.2))).mpr h3

private theorem w658486 (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (hκ : ∀ v, κ v ^ 2 ≤ 1) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖(if (fun i => (v i : ZMod p)) = x then
        (κ v : ℂ) * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0)‖ ≤
      w808314 (τ.im / (24 * p)) (v 0) *
        (w808314 (τ.im / (24 * p)) (v 1) * w808314 (τ.im / (24 * p)) (v 2)) := by
  have hpos : 0 ≤ w808314 (τ.im / (24 * p)) (v 0) *
      (w808314 (τ.im / (24 * p)) (v 1) * w808314 (τ.im / (24 * p)) (v 2)) := by
    unfold w808314
    positivity
  split_ifs
  · rw [norm_mul, Complex.norm_exp, Complex.norm_intCast]
    have hk : |(κ v : ℝ)| ≤ 1 := by
      have := (sq_le_one_iff_abs_le_one (κ v)).mp (hκ v)
      exact_mod_cast this
    have w379370 : (2 * π * Complex.I * τ * ((v ⬝ᵥ v : ℤ) : ℂ) / (48 * p)) =
        ((2 * π * (v ⬝ᵥ v : ℤ) / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
      push_cast
      ring
    have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have w107972 : 2 * π * ((v ⬝ᵥ v : ℤ) : ℝ) / (48 * p) * -τ.im =
        -π * (τ.im / (24 * p)) * (v 0 : ℝ) ^ 2 +
          (-π * (τ.im / (24 * p)) * (v 1 : ℝ) ^ 2 + -π * (τ.im / (24 * p)) * (v 2 : ℝ) ^ 2) := by
      simp only [dotProduct, Fin.sum_univ_three]
      push_cast
      field_simp
      ring
    rw [w379370, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im, w107972, exp_add, exp_add]
    unfold w808314
    exact (mul_le_mul_of_nonneg_right hk hpos).trans_eq (one_mul _)
  · rw [norm_zero]
    exact hpos

private theorem w226779 (p : ℕ) [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (hκ : ∀ v, κ v ^ 2 ≤ 1) (hτ : 1 / 2 ≤ τ.im) (x : Fin 3 → ZMod p) :
    ‖w387988.w453003 κ τ x‖ ≤ 1000 * (p : ℝ) ^ 2 := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hy := τ.im_pos
  have ha : 0 < τ.im / (24 * p) := by positivity
  refine (tsum_of_norm_bounded (w938544 ha) (w658486 p κ τ hκ x)).trans ?_
  have hsq : (∑' n, w808314 (τ.im / (24 * p)) n) ^ 2 ≤ 49 / 25 * max 1 (τ.im / (24 * p))⁻¹ :=
    w534781 ha
  have hinv : (τ.im / (24 * p))⁻¹ ≤ 48 * p := by
    rw [inv_div, div_le_iff₀ hy]
    nlinarith
  have hmax : max 1 (τ.im / (24 * p))⁻¹ ≤ 48 * p := max_le (by linarith) hinv
  have hS0 : 0 ≤ ∑' n, w808314 (τ.im / (24 * p)) n := tsum_nonneg fun _ => (exp_pos _).le
  set S := ∑' n, w808314 (τ.im / (24 * p)) n
  have hS2 : S ^ 2 ≤ 95 * p := by nlinarith
  have hS1 : S ≤ 10 * p := by nlinarith
  nlinarith [mul_le_mul hS2 hS1 hS0 (by positivity)]

private theorem w359388 {τ : ℍ} (hτ : 1 / 2 ≤ τ.im) : ‖eta (τ : ℂ)‖ ≤ 2 := by
  set r := rexp (-2 * π * τ.im) with w125413
  have hr0 : 0 ≤ r := (exp_pos _).le
  have w807921 : r ≤ 1 / 4 := by
    have h1 : -2 * π * τ.im ≤ -3 := by nlinarith [pi_gt_three]
    have h2 : rexp (-3) ≤ 1 / 4 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (3 : ℝ)]
    exact (exp_le_exp.mpr h1).trans h2
  have hq : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = r := by
    simp [w125413, Function.Periodic.qParam, Complex.norm_exp]
  have hm : Multipliable fun n => 1 - eta_q n (τ : ℂ) :=
    multipliableLocallyUniformlyOn_eta.multipliable τ.2
  have w702938 : ∑' i : ℕ, r ^ i = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 (by linarith)
  have hfin : ∀ s : Finset ℕ, ∏ i ∈ s, ‖1 - eta_q i (τ : ℂ)‖ ≤ rexp (1 / 3) := by
    intro s
    calc ∏ i ∈ s, ‖1 - eta_q i (τ : ℂ)‖ ≤ ∏ i ∈ s, (1 + r * r ^ i) := by
          refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, eta_q, norm_pow, hq, pow_succ']
      _ ≤ rexp (∑ i ∈ s, r * r ^ i) := prod_one_add_le_exp_sum s fun i => by positivity
      _ ≤ rexp (1 / 3) := by
        apply exp_le_exp.mpr
        rw [← Finset.mul_sum]
        have hsum : ∑ i ∈ s, r ^ i ≤ (1 - r)⁻¹ := by
          rw [← w702938]
          exact (summable_geometric_of_lt_one hr0 (by linarith)).sum_le_tsum s
            (fun i _ => by positivity)
        have h1r : 0 < 1 - r := by linarith
        calc r * ∑ i ∈ s, r ^ i ≤ r * (1 - r)⁻¹ := mul_le_mul_of_nonneg_left hsum hr0
          _ ≤ 1 / 3 := by
            rw [← div_eq_mul_inv, div_le_iff₀ h1r]
            linarith
  have w728137 : ‖∏' n, (1 - eta_q n (τ : ℂ))‖ ≤ rexp (1 / 3) :=
    le_of_tendsto' hm.hasProd.norm hfin
  have w354342 : rexp (1 / 3) ≤ 2 := by
    rw [← exp_log (by norm_num : (0 : ℝ) < 2)]
    exact exp_le_exp.mpr (by linarith [log_two_gt_d9])
  have w777271 : ‖Function.Periodic.qParam 24 (τ : ℂ)‖ ≤ 1 := by
    have := UpperHalfPlane.norm_qParam_lt_one 24 τ
    exact_mod_cast this.le
  rw [eta, norm_mul]
  calc ‖Function.Periodic.qParam 24 (τ : ℂ)‖ * ‖∏' n, (1 - eta_q n (τ : ℂ))‖ ≤ 1 * 2 :=
        mul_le_mul w777271 (w728137.trans w354342) (norm_nonneg _) zero_le_one
    _ = 2 := one_mul _

public theorem w472871 : w485058 := by
  intro p _ κ τ hκ hτ
  have hy := w920583 hτ
  exact ⟨w359388 hy, fun x => w226779 p κ τ hκ hy x⟩

end w439130.v262029.v131027
