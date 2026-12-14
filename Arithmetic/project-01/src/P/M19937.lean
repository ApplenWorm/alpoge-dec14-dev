import Mathlib
import P.M59757
import P.M97486
import P.M62152

set_option autoImplicit false
noncomputable section
namespace w810138.w468798
open Matrix Complex Filter Topology w810138.w468798.w898508 w810138.w468798.w102622

variable {g : ℕ}

private def w816129 (n : Fin g → ℤ) : Fin g → ℂ := fun j => (n j : ℂ)

private def w349535 (n : Fin g → ℤ) : (w541248 g × (Fin g → ℂ)) →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun e => 2 * Real.pi * I * (w816129 n ⬝ᵥ sym e.1 *ᵥ w816129 n / 2 + w816129 n ⬝ᵥ e.2)
      map_add' := fun e e' => by
        simp only [Prod.fst_add, Prod.snd_add, w880025, add_mulVec, dotProduct_add]
        ring
      map_smul' := fun c e => by
        simp only [Prod.smul_fst, Prod.smul_snd, w041140, smul_mulVec, dotProduct_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }

private lemma w937312 (n : Fin g → ℤ) (e : w541248 g × (Fin g → ℂ)) :
    w349535 n e = 2 * Real.pi * I * (w816129 n ⬝ᵥ sym e.1 *ᵥ w816129 n / 2 + w816129 n ⬝ᵥ e.2) :=
  rfl

private def w245421 (y : w768082 g → ℂ) : Fin g → ℂ := fun j => -y (.inr j)

private def w840891 (y : w768082 g → ℂ) : Fin g → ℂ := fun j => y (.inl j)

private def w037478 (v : w541248 g) (y : w768082 g → ℂ) : ℂ :=
  ex (w245421 y ⬝ᵥ sym v *ᵥ w245421 y / 2 + w245421 y ⬝ᵥ w840891 y / 2)

private def w659792 (v : w541248 g) (y : w768082 g → ℂ) : Fin g → ℂ :=
  sym v *ᵥ w245421 y + w840891 y

private lemma w992188 (k : w612121 g) (q : w541248 g × (w768082 g → ℂ)) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => p.1 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℂ (w541248 g) (w768082 g → ℂ))).analyticAt q

private lemma w438339 (k : w768082 g) (q : w541248 g × (w768082 g → ℂ)) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => p.2 k) q :=
  ((ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℂ (w541248 g) (w768082 g → ℂ))).analyticAt q

private lemma w997348 (i j : Fin g) (q : w541248 g × (w768082 g → ℂ)) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => sym p.1 i j) q := by
  by_cases h : i ≤ j
  · simp only [sym, of_apply, dite_eq_left h]
    exact w992188 _ q
  · simp only [sym, of_apply, dite_eq_right h]
    exact w992188 _ q

private lemma w655355 (q : w541248 g × (w768082 g → ℂ)) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w659792 p.1 p.2) q := by
  show AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => fun i => w659792 p.1 p.2 i) q
  refine AnalyticAt.pi fun i => ?_
  have h1 := fun j => w997348 i j q
  have h2 := fun k => w438339 (g := g) k q
  simp only [w659792, Pi.add_apply, mulVec, dotProduct, w245421, w840891]
  fun_prop

private lemma w377680 (q : w541248 g × (w768082 g → ℂ)) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w037478 p.1 p.2) q := by
  have h1 := fun i j => w997348 (g := g) i j q
  have h2 := fun k => w438339 (g := g) k q
  simp only [w037478, ex, mulVec, dotProduct, w245421, w840891]
  fun_prop


private lemma w404183 (n : Fin g → ℤ) :
    ‖w349535 n‖ ≤ 2 * Real.pi * ((g : ℝ) ^ 2 * ‖w816129 n‖ ^ 2 + g * ‖w816129 n‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun e => ?_
  rw [w937312]
  have hQ := (w813733 (w816129 n) (sym e.1 *ᵥ w816129 n)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w496149 e.1 (w816129 n))
      (norm_nonneg _)) (Nat.cast_nonneg g))
  have hL := w813733 (w816129 n) e.2
  have h1 : ‖e.1‖ ≤ ‖e‖ := norm_fst_le e
  have h2 : ‖e.2‖ ≤ ‖e‖ := norm_snd_le e
  have hN := norm_nonneg (w816129 n)
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have w860464 : (g : ℝ) ^ 2 * ‖w816129 n‖ ^ 2 * ‖e.1‖ ≤ (g : ℝ) ^ 2 * ‖w816129 n‖ ^ 2 * ‖e‖ :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h2' : (g : ℝ) * ‖w816129 n‖ * ‖e.2‖ ≤ (g : ℝ) * ‖w816129 n‖ * ‖e‖ :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have w081924 : ‖w816129 n ⬝ᵥ sym e.1 *ᵥ w816129 n / 2 + w816129 n ⬝ᵥ e.2‖ ≤
      ‖w816129 n ⬝ᵥ sym e.1 *ᵥ w816129 n‖ / 2 + ‖w816129 n ⬝ᵥ e.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_ofNat]
  have hnn : 0 ≤ ‖w816129 n ⬝ᵥ sym e.1 *ᵥ w816129 n‖ := norm_nonneg _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.pi_pos.le]
  have hpi := Real.pi_pos
  nlinarith

private lemma w592787 (A : w300491 g) (n : Fin g → ℤ) :
    (w816129 n ⬝ᵥ A *ᵥ w816129 n).im = (fun j => (n j : ℝ)) ⬝ᵥ A.map im *ᵥ fun j => (n j : ℝ) := by
  simp [dotProduct, mulVec, w816129, Complex.im_sum, Complex.mul_im, Finset.mul_sum]

private lemma w971983 (n : Fin g → ℤ) : ‖(fun j => (n j : ℝ))‖ = ‖w816129 n‖ := by
  have h : ∀ j, ‖(n j : ℝ)‖ = ‖w816129 n j‖ := fun j => by simp [w816129]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_)
  · rw [h j]
    exact norm_le_pi_norm (w816129 n) j
  · rw [← h j]
    exact norm_le_pi_norm (fun j => (n j : ℝ)) j

private lemma w486554 {v : w541248 g} {m : ℝ}
    (hm : ∀ x : Fin g → ℝ, m * ‖x‖ ^ 2 ≤ x ⬝ᵥ (sym v).map im *ᵥ x) (n : Fin g → ℤ) (z : Fin g → ℂ) :
    (w349535 n (v, z)).re ≤ -(Real.pi * m * ‖w816129 n‖ ^ 2) + 2 * Real.pi * g * ‖z‖ * ‖w816129 n‖ := by
  have w795422 : (w349535 n (v, z)).re = -(Real.pi * (w816129 n ⬝ᵥ sym v *ᵥ w816129 n).im) -
      2 * Real.pi * (w816129 n ⬝ᵥ z).im := by
    rw [w937312]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hQ := hm (fun j => (n j : ℝ))
  rw [w971983, ← w592787] at hQ
  have hL : -(w816129 n ⬝ᵥ z).im ≤ g * (‖w816129 n‖ * ‖z‖) :=
    (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans (w813733 _ _))
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left hQ hpi.le
  have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [w795422]
  nlinarith

private lemma w111367 (v : w541248 g) (y η : w768082 g → ℂ) (s : ℂ) :
    w659792 v (y + s • η) = w659792 v y + s • w659792 v η := by
  have h1 : w245421 (y + s • η) = w245421 y + s • w245421 η := by
    ext j; simp only [w245421, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : w840891 (y + s • η) = w840891 y + s • w840891 η := by
    ext j; simp only [w840891, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [w659792, h1, h2, mulVec_add, mulVec_smul, smul_add]
  abel

private lemma w121605 (v : w541248 g) (y η : w768082 g → ℂ) (s : ℂ) :
    w037478 v (y + s • η) = exp (2 * Real.pi * I *
      ((w245421 y ⬝ᵥ sym v *ᵥ w245421 y / 2 + w245421 y ⬝ᵥ w840891 y / 2) +
        s * (w245421 η ⬝ᵥ sym v *ᵥ w245421 y +
          (w245421 η ⬝ᵥ w840891 y + w245421 y ⬝ᵥ w840891 η) / 2) +
        s ^ 2 * (w245421 η ⬝ᵥ sym v *ᵥ w245421 η / 2 + w245421 η ⬝ᵥ w840891 η / 2))) := by
  have h1 : w245421 (y + s • η) = w245421 y + s • w245421 η := by
    ext j; simp only [w245421, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have h2 : w840891 (y + s • η) = w840891 y + s • w840891 η := by
    ext j; simp only [w840891, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hc := w121944 (w622025 v) (w245421 y) (w245421 η)
  rw [w037478, ex, h1, h2]
  congr 1
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hc]
  ring

private lemma w832967 (η X : w768082 g → ℂ) :
    η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ X = (fun j => η (.inr j)) ⬝ᵥ (fun j => X (.inl j)) -
      (fun j => η (.inl j)) ⬝ᵥ (fun j => X (.inr j)) := by
  simp only [Matrix.J, dotProduct, Fintype.sum_sum_type, fromBlocks_mulVec, Sum.elim_inl, Sum.elim_inr,
    zero_mulVec, neg_mulVec, one_mulVec, Pi.neg_apply, zero_add, add_zero,
    Function.comp_apply, mul_neg, Finset.sum_neg_distrib]
  ring
private lemma w864093 (v : w541248 g) (y : w768082 g → ℂ) (n : Fin g → ℤ) :
    w179415 (sym v) y n = w037478 v y * exp (w349535 n (v, w659792 v y)) := by
  have hs := w622025 v
  have e1 : w245421 y = fun j => -y (.inr j) := rfl
  have e2 : w840891 y = fun j => y (.inl j) := rfl
  have w694113 : w816129 n = fun j => (n j : ℂ) := rfl
  simp only [w179415, w037478, w937312, w659792, ex, e1, e2, w694113]
  rw [← Complex.exp_add]
  congr 1
  have key : ∀ u w : Fin g → ℂ, u ⬝ᵥ sym v *ᵥ w = w ⬝ᵥ sym v *ᵥ u := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  set a : Fin g → ℂ := fun j => -y (.inr j)
  set b : Fin g → ℂ := fun j => y (.inl j)
  set m : Fin g → ℂ := fun j => (n j : ℂ)
  have hu : (fun j => (n j : ℂ) - y (.inr j)) = m + a := by
    ext j; simp [m, a, sub_eq_add_neg]
  have hy : (fun j => y (.inr j)) = -a := by ext j; simp [a]
  rw [hu, hy, key (m + a) (m + a)]
  simp only [dotProduct_add, add_dotProduct, mulVec_add, neg_dotProduct]
  rw [key a m]
  ring

private lemma w190185 (v : w541248 g) (y : w768082 g → ℂ) :
    w864701 (sym v) y = w037478 v y * ∑' n, exp (w349535 n (v, w659792 v y)) := by
  simp only [w864701, w864093, tsum_mul_left]

private lemma w023244 {v : w541248 g} (w573381 : v ∈ w624951 g) (z : Fin g → ℂ) :
    ∃ r > 0, Summable fun n : Fin g → ℤ =>
      (1 + ‖w816129 n‖) * Real.exp ((w349535 n (v, z)).re + r * ‖w349535 n‖) := by
  obtain ⟨-, hY⟩ : sym v ∈ w499241 g := w573381
  obtain ⟨m, hm, w904298⟩ := w177893 hY
  set r : ℝ := m / (4 * ((g : ℝ) ^ 2 + 1)) with hr
  have hr0 : 0 < r := by positivity
  have w840286 : r * (g : ℝ) ^ 2 ≤ m / 4 := by
    rw [hr, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg (g : ℝ)]
  set D : ℝ := 2 * Real.pi * g * (‖z‖ + r) with hD
  set c : ℝ := 1 / ((g : ℝ) + 1) with hc
  have hc0 : 0 < c := by positivity
  have hcg : c * g ≤ 1 := by
    rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  set K : ℝ := (D + 2) ^ 2 / (2 * Real.pi * m) with hK
  have hpi := Real.pi_pos
  refine ⟨r, hr0, ((w668477 (fun x => (Real.exp_pos _).le)
    (w250708 hc0) g).mul_left (Real.exp K)).of_nonneg_of_le
      (fun n => by positivity) fun n => ?_⟩
  have w595136 : 0 ≤ ‖w816129 n‖ := norm_nonneg _
  have hnorm := w404183 n
  have w795422 := w486554 w904298 n z
  have hsum : c * ∑ j, |(n j : ℝ)| ≤ ‖w816129 n‖ := by
    have hs1 : ∑ j, |(n j : ℝ)| ≤ g * ‖w816129 n‖ :=
      calc ∑ j, |(n j : ℝ)| ≤ ∑ _j : Fin g, ‖w816129 n‖ := Finset.sum_le_sum fun j _ => by
            have hj : |(n j : ℝ)| = ‖w816129 n j‖ := by simp [w816129]
            rw [hj]
            exact norm_le_pi_norm (w816129 n) j
        _ = g * ‖w816129 n‖ := by simp
    nlinarith [mul_le_mul_of_nonneg_left hs1 hc0.le, mul_le_mul_of_nonneg_right hcg w595136]
  have w728137 : ∏ j, Real.exp (-(c * |(n j : ℝ)|)) = Real.exp (-(c * ∑ j, |(n j : ℝ)|)) := by
    rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [w728137, ← Real.exp_add]
  have h1 := mul_le_mul_of_nonneg_left hnorm hr0.le
  have h2 : 2 * Real.pi * (r * (g : ℝ) ^ 2) * ‖w816129 n‖ ^ 2 ≤
      2 * Real.pi * (m / 4) * ‖w816129 n‖ ^ 2 := by gcongr
  have hsq : -(Real.pi * m / 2) * ‖w816129 n‖ ^ 2 + (D + 2) * ‖w816129 n‖ ≤ K := by
    rw [← sub_nonneg]
    have h : K - (-(Real.pi * m / 2) * ‖w816129 n‖ ^ 2 + (D + 2) * ‖w816129 n‖) =
        (Real.pi * m * ‖w816129 n‖ - (D + 2)) ^ 2 / (2 * Real.pi * m) := by
      rw [hK]
      field_simp
      ring
    rw [h]
    positivity
  calc (1 + ‖w816129 n‖) * Real.exp ((w349535 n (v, z)).re + r * ‖w349535 n‖)
      ≤ Real.exp ‖w816129 n‖ * Real.exp ((w349535 n (v, z)).re + r * ‖w349535 n‖) := by
        gcongr
        linarith [Real.add_one_le_exp ‖w816129 n‖]
    _ = Real.exp (‖w816129 n‖ + ((w349535 n (v, z)).re + r * ‖w349535 n‖)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (K + -(c * ∑ j, |(n j : ℝ)|)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [hD] at hsq
        nlinarith

private lemma w783384 {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {c : ι → ℂ} {ℓ : ι → E →L[ℂ] ℂ} {e e' : E} {r : ℝ}
    (hs : Summable fun n => ‖c n‖ * Real.exp ((ℓ n e).re + r * ‖ℓ n‖)) (he : e' ∈ Metric.ball e r) :
    Summable fun n => c n * exp (ℓ n e') := by
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [norm_mul, Complex.norm_exp]
  gcongr
  have h1 : (ℓ n e').re = (ℓ n e).re + (ℓ n (e' - e)).re := by simp [map_sub]
  have h2 : (ℓ n (e' - e)).re ≤ ‖ℓ n‖ * ‖e' - e‖ :=
    (re_le_norm _).trans ((ℓ n).le_opNorm _)
  have h3 : ‖e' - e‖ < r := by rwa [← dist_eq_norm]
  nlinarith [norm_nonneg (ℓ n), norm_nonneg (e' - e)]

private lemma w340784 (v : w541248 g) (y : w768082 g → ℂ) (j : Fin g)
    (h1 : Summable fun n => exp (w349535 n (v, w659792 v y)))
    (h2 : Summable fun n => w816129 n j * exp (w349535 n (v, w659792 v y))) :
    w901389 (sym v) y j = w037478 v y * (∑' n, w816129 n j * exp (w349535 n (v, w659792 v y)) +
      w245421 y j * ∑' n, exp (w349535 n (v, w659792 v y))) := by
  have w220495 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * w179415 (sym v) y n =
      w037478 v y * (w816129 n j * exp (w349535 n (v, w659792 v y)) +
        w245421 y j * exp (w349535 n (v, w659792 v y))) := by
    intro n
    rw [w864093]
    simp only [w816129, w245421]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * w179415 (sym v) y n = _
  simp_rw [w220495]
  rw [tsum_mul_left, h2.tsum_add (h1.mul_left _), tsum_mul_left]

private lemma w939374 (τ : w300491 g) (y : w768082 g → ℚ) : w456816 τ y = w864701 τ fun i => (y i : ℂ) := by
  simp only [w456816, w864701, w179415]
  congr 1
  ext n
  congr 1
  have hu : (fun j => (n j : ℂ) + -((y (.inr j) : ℚ) : ℂ)) = fun j => (n j : ℂ) - ((y (.inr j) : ℚ) : ℂ) := by
    ext j; ring
  have ha : (fun j => -((y (.inr j) : ℚ) : ℂ)) = -fun j => ((y (.inr j) : ℚ) : ℂ) := rfl
  rw [hu, ha, neg_dotProduct]
  ring

private lemma w584458 (hM : w073886) {v : w541248 g} (w573381 : v ∈ w624951 g) (y : w768082 g → ℂ) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w864701 (sym p.1) p.2) (v, y) := by
  obtain ⟨r, hr, hs⟩ := w023244 w573381 (w659792 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((w349535 n (v, w659792 v y)).re + r * ‖w349535 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (w816129 n)]
  have hG := (hM (w541248 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) w349535
    (v, w659792 v y) r hr hs1).1
  have hcomp : AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => (p.1, w659792 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (w655355 _)
  refine ((w377680 (v, y)).mul (hG.comp_of_eq hcomp rfl)).congr
    (Eventually.of_forall fun p => ?_)
  show w037478 p.1 p.2 * ∑' n, 1 * exp (w349535 n (p.1, w659792 p.1 p.2)) =
    w864701 (sym p.1) p.2
  rw [w190185]
  simp only [one_mul]

private lemma w270448 (hM : w073886) {v : w541248 g} (w573381 : v ∈ w624951 g) (y : w768082 g → ℂ) (j : Fin g) :
    AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w901389 (sym p.1) p.2 j) (v, y) := by
  obtain ⟨r, hr, hs⟩ := w023244 w573381 (w659792 v y)
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(1 : ℂ)‖ * Real.exp ((w349535 n (v, w659792 v y)).re + r * ‖w349535 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      rw [norm_one]
      gcongr
      linarith [norm_nonneg (w816129 n)]
  have hsj : Summable fun n : Fin g → ℤ =>
      ‖w816129 n j‖ * Real.exp ((w349535 n (v, w659792 v y)).re + r * ‖w349535 n‖) :=
    hs.of_nonneg_of_le (fun n => by positivity) fun n => by
      gcongr
      linarith [norm_le_pi_norm (w816129 n) j]
  have hG := (hM (w541248 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => (1 : ℂ)) w349535
    (v, w659792 v y) r hr hs1).1
  have hH := (hM (w541248 g × (Fin g → ℂ)) (Fin g → ℤ) (fun n => w816129 n j) w349535
    (v, w659792 v y) r hr hsj).1
  have hcomp : AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => (p.1, w659792 p.1 p.2)) (v, y) :=
    analyticAt_fst.prod (w655355 _)
  have hu : AnalyticAt ℂ (fun p : w541248 g × (w768082 g → ℂ) => w245421 p.2 j) (v, y) :=
    (w438339 _ (v, y)).neg
  refine ((w377680 (v, y)).mul ((hH.comp_of_eq hcomp rfl).add
    (hu.mul (hG.comp_of_eq hcomp rfl)))).congr ?_
  have hball : ∀ᶠ p in 𝓝 (v, y), (p.1, w659792 p.1 p.2) ∈ Metric.ball (v, w659792 v y) r :=
    hcomp.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hball] with p hp
  rw [w340784 p.1 p.2 j (by simpa using w783384 hs1 hp) (w783384 hsj hp)]
  simp only [Pi.mul_apply, Pi.add_apply, Function.comp_apply, one_mul]

private lemma w806462 (hM : w073886) {v : w541248 g} (w573381 : v ∈ w624951 g) (y : w768082 g → ℂ) (η : w768082 g → ℂ) :
    fderiv ℂ (w864701 (sym v)) y η = -(2 * Real.pi * I) * (η ⬝ᵥ Matrix.J (Fin g) ℂ *ᵥ
      (fromRows (sym v) (1 : w300491 g) *ᵥ w901389 (sym v) y + (w864701 (sym v) y / 2) • y)) := by
  have hτ := w622025 v
  obtain ⟨r, hr, hs⟩ := w023244 w573381 (w659792 v y)
  set e0 : w541248 g × (Fin g → ℂ) := (v, w659792 v y) with he0
  have hs1 : Summable fun n : Fin g → ℤ =>
      ‖(fun _ => (1 : ℂ)) n‖ * Real.exp ((w349535 n e0).re + r * ‖w349535 n‖) := by
    refine hs.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    rw [norm_one]
    gcongr
    linarith [norm_nonneg (w816129 n)]
  obtain ⟨hA, hD⟩ := hM (w541248 g × (Fin g → ℂ)) (Fin g → ℤ) (fun _ => 1) w349535 e0 r hr hs1
  simp only [one_mul] at hA hD
  set G : w541248 g × (Fin g → ℂ) → ℂ := fun e => ∑' n, exp (w349535 n e) with hG
  have hsj : ∀ j, Summable fun n => w816129 n j * exp (w349535 n e0) := fun j =>
    w783384 (c := fun n => w816129 n j) (hs.of_nonneg_of_le (fun n => by positivity)
      (fun n => by gcongr; exact (norm_le_pi_norm (w816129 n) j).trans (le_add_of_nonneg_left zero_le_one)))
      (Metric.mem_ball_self hr)
  have hs0 : Summable fun n => exp (w349535 n e0) := by
    simpa using w783384 hs1 (Metric.mem_ball_self hr)
  set S : Fin g → ℂ := fun j => ∑' n, w816129 n j * exp (w349535 n e0) with hS
  set P := w037478 v y with hP
  have hW : w901389 (sym v) y = P • (S + G e0 • w245421 y) := by
    ext j
    rw [w340784 v y j hs0 (hsj j)]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hS, hG]
    ring
  have hT : w864701 (sym v) y = P * G e0 := w190185 v y
  set w : w541248 g × (Fin g → ℂ) := (0, w659792 v η) with hw
  have w188873 : fderiv ℂ G e0 w = 2 * Real.pi * I * (w659792 v η ⬝ᵥ S) := by
    refine (hD w).unique ?_
    have hsum := (hasSum_sum fun j (_ : j ∈ Finset.univ) =>
      ((hsj j).hasSum.mul_left (w659792 v η j))).mul_left (2 * Real.pi * I)
    convert hsum using 1
    swap
    · simp only [dotProduct, hS]
    funext n
    rw [w937312, hw, w638329, zero_mulVec, dotProduct_zero, zero_div, zero_add, dotProduct,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [w816129]
    ring
  have hdiff : DifferentiableAt ℂ (w864701 (sym v)) y := by
    have h := (w584458 hM w573381 y).differentiableAt
    have hc : DifferentiableAt ℂ (fun y' : w768082 g → ℂ => ((v, y') : w541248 g × (w768082 g → ℂ))) y := by fun_prop
    exact h.comp y hc
  have w706694 : HasDerivAt (fun s : ℂ => y + s • η) η 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const η).const_add y
  have h1 : HasDerivAt (fun s : ℂ => w864701 (sym v) (y + s • η)) (fderiv ℂ (w864701 (sym v)) y η) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) w706694 (by simp)
  set w828684 := w245421 y ⬝ᵥ sym v *ᵥ w245421 y / 2 + w245421 y ⬝ᵥ w840891 y / 2 with w307765
  set w413276 := w245421 η ⬝ᵥ sym v *ᵥ w245421 y +
    (w245421 η ⬝ᵥ w840891 y + w245421 y ⬝ᵥ w840891 η) / 2 with w146387
  set w565278 := w245421 η ⬝ᵥ sym v *ᵥ w245421 η / 2 + w245421 η ⬝ᵥ w840891 η / 2 with w376242
  have w990265 : (fun s : ℂ => w864701 (sym v) (y + s • η)) =
      fun s => exp (2 * Real.pi * I * (w828684 + s * w413276 + s ^ 2 * w565278)) * G (e0 + s • w) := by
    funext s
    rw [w190185, w121605, w111367]
    simp only [he0, hw, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hG]
    rfl
  have hE : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (w828684 + s * w413276 + s ^ 2 * w565278)))
      (exp (2 * Real.pi * I * w828684) * (2 * Real.pi * I * w413276)) 0 := by
    have hq : HasDerivAt (fun s : ℂ => 2 * Real.pi * I * (w828684 + s * w413276 + s ^ 2 * w565278))
        (2 * Real.pi * I * w413276) 0 := by
      have := ((((hasDerivAt_id (0 : ℂ)).mul_const w413276).add
        ((hasDerivAt_pow 2 (0 : ℂ)).mul_const w565278)).const_add w828684).const_mul (2 * Real.pi * I)
      convert this using 1
      · funext s; simp only [id, Pi.add_apply]; ring
      · simp
    convert hq.cexp using 1
    simp
  have w146628 : HasDerivAt (fun s : ℂ => e0 + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add e0
  have w816495 : HasDerivAt (fun s : ℂ => G (e0 + s • w)) (fderiv ℂ G e0 w) 0 :=
    hA.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) w146628 (by simp)
  have h2 : HasDerivAt (fun s : ℂ => exp (2 * Real.pi * I * (w828684 + s * w413276 + s ^ 2 * w565278)) * G (e0 + s • w))
      (exp (2 * Real.pi * I * w828684) * (2 * Real.pi * I * w413276) * G e0 +
        exp (2 * Real.pi * I * w828684) * fderiv ℂ G e0 w) 0 := by
    convert hE.mul w816495 using 1
    simp
  rw [← w990265] at h2
  rw [h1.unique h2, w188873, hW, hT]
  have hPQ : exp (2 * Real.pi * I * w828684) = P := rfl
  rw [hPQ, w832967]
  have e1 : (fun j => η (Sum.inr j)) = -w245421 η := by ext j; simp [w245421]
  have e2 : (fun j => η (Sum.inl j)) = w840891 η := rfl
  have w694113 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : w300491 g) *ᵥ V + c • y) (Sum.inl j)) =
      sym v *ᵥ V + c • w840891 y := by
    intro V c; ext j; simp [fromRows_mulVec, w840891]
  have w033666 : ∀ (V : Fin g → ℂ) (c : ℂ), (fun j => (fromRows (sym v) (1 : w300491 g) *ᵥ V + c • y) (Sum.inr j)) =
      V - c • w245421 y := by
    intro V c; ext j; simp [fromRows_mulVec, w245421, sub_eq_add_neg]
  rw [e1, e2, w694113, w033666, w146387]
  have w456038 : (sym v *ᵥ w245421 η) ⬝ᵥ S = w245421 η ⬝ᵥ sym v *ᵥ S := by
    rw [dotProduct_comm, w121944 hτ]
  have w475049 : w245421 y ⬝ᵥ w840891 η = w840891 η ⬝ᵥ w245421 y := dotProduct_comm _ _
  simp only [w659792, add_dotProduct, dotProduct_add, dotProduct_sub, neg_dotProduct, dotProduct_smul,
    mulVec_add, mulVec_smul, smul_eq_mul, w456038, w475049]
  ring

private lemma w827206 {v : w541248 g} (w573381 : v ∈ w624951 g) (y : w768082 g → ℂ) (t : Fin g → ℂ) :
    ∃ κ : ℂ, κ ≠ 0 ∧
      w901389 (sym v) (y + fromRows (sym v) (1 : w300491 g) *ᵥ t) = κ • (w901389 (sym v) y - w864701 (sym v) y • t) := by
  obtain ⟨r, hr, hS⟩ := w023244 w573381 (w659792 v y)
  have hle : ∀ (c : (Fin g → ℤ) → ℂ), (∀ n, ‖c n‖ ≤ 1 + ‖w816129 n‖) →
      Summable fun n => c n * exp (w349535 n (v, w659792 v y)) := fun c hc =>
    w783384 (hS.of_nonneg_of_le (fun n => by positivity)
      (fun n => mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le)) (Metric.mem_ball_self hr)
  have h1 : Summable fun n => exp (w349535 n (v, w659792 v y)) := by
    simpa using hle (fun _ => 1) (fun n => by simp)
  have h2 : ∀ j, Summable fun n => w816129 n j * exp (w349535 n (v, w659792 v y)) := fun j =>
    hle (fun n => w816129 n j) (fun n => (norm_le_pi_norm (w816129 n) j).trans (le_add_of_nonneg_left zero_le_one))
  have s1 : Summable fun n => w179415 (sym v) y n := by
    simp_rw [w864093]
    exact h1.mul_left _
  have s2 : ∀ j, Summable fun n : Fin g → ℤ => ((n j : ℂ) - y (.inr j)) * w179415 (sym v) y n := by
    intro j
    have w220495 : ∀ n : Fin g → ℤ, ((n j : ℂ) - y (.inr j)) * w179415 (sym v) y n =
        w037478 v y * (w816129 n j * exp (w349535 n (v, w659792 v y)) +
          w245421 y j * exp (w349535 n (v, w659792 v y))) := by
      intro n
      rw [w864093]
      simp only [w816129, w245421]
      ring
    simp_rw [w220495]
    exact ((h2 j).add (h1.mul_left _)).mul_left _
  set τ := sym v
  set y' := y + fromRows τ (1 : w300491 g) *ᵥ t with hy'
  set b : Fin g → ℂ := fun j => y (.inl j)
  set c : Fin g → ℂ := fun j => y (.inr j)
  have hsymm : ∀ p q : Fin g → ℂ, p ⬝ᵥ τ *ᵥ q = q ⬝ᵥ τ *ᵥ p := by
    intro p q
    rw [dotProduct_mulVec, dotProduct_comm, ← vecMul_transpose, (w622025 v).eq]
  refine ⟨ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2), Complex.exp_ne_zero _, ?_⟩
  have hT : ∀ n : Fin g → ℤ, w179415 τ y' n = ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) * w179415 τ y n := by
    intro n
    set u : Fin g → ℂ := fun j => (n j : ℂ) - y (.inr j)
    have hu' : (fun j => (n j : ℂ) - y' (.inr j)) = u - t := by
      funext j
      simp [hy', u, fromRows_mulVec]
      ring
    have hb' : (fun j => y' (.inl j)) = b + τ *ᵥ t := by
      funext j
      simp [hy', b, fromRows_mulVec]
    have hc' : (fun j => y' (.inr j)) = c + t := by
      funext j
      simp [hy', c, fromRows_mulVec]
    simp only [w179415, ex]
    rw [hu', hb', hc', ← Complex.exp_add]
    congr 1
    have h3 := hsymm t u
    simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, mulVec_sub]
    linear_combination (-(2 * Real.pi * I) / 2) * h3
  funext j
  have hw : ∀ n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * w179415 τ y' n =
      ex (c ⬝ᵥ τ *ᵥ t / 2 - t ⬝ᵥ b / 2) *
        (((n j : ℂ) - y (.inr j)) * w179415 τ y n - t j * w179415 τ y n) := by
    intro n
    rw [hT]
    simp [hy', fromRows_mulVec]
    ring
  show ∑' n : Fin g → ℤ, ((n j : ℂ) - y' (.inr j)) * w179415 τ y' n = _
  simp_rw [hw]
  rw [tsum_mul_left, (s2 j).tsum_sub (s1.mul_left _), tsum_mul_left]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, w901389, w864701]
  ring

theorem w113030 : w516545 := fun hM _ =>
  ⟨fun τ y => w939374 τ y, fun _ w573381 y =>
    ⟨w584458 hM w573381 y, fun j => w270448 hM w573381 y j, fun η => w806462 hM w573381 y η,
      fun t => w827206 w573381 y t⟩⟩

end w810138.w468798
