import Mathlib
import P.M33870
import P.M62015
import P.M67446
import P.M40338

namespace v648205
namespace Core
namespace v359570

open Complex Filter Topology MeasureTheory

private lemma w960875 (a b t : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (ht : t ∈ Set.uIcc a b) :
    t ≠ 0 := by
  rw [Set.uIcc_of_le hab] at ht
  exact (by linarith [ht.1] : (0 : ℝ) < t).ne'

private lemma w278567 (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc a b) :=
  continuousOn_id.inv₀ (fun t ht => w960875 a b t ha hab ht)

private lemma w666455 (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun t : ℝ => (t ^ 2)⁻¹) (Set.uIcc a b) :=
  (continuousOn_pow 2).inv₀ (fun t ht => pow_ne_zero 2 (w960875 a b t ha hab ht))

private lemma w707899 (x t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) 2) :
    w168869 x t * t⁻¹ = (x - 2) * (1 - t⁻¹) := by
  have w846707 := w960875 1 2 t le_rfl (by norm_num) ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold w168869
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma w811035 (x t : ℝ) (hx : 2 ≤ x) (ht : t ∈ Set.uIcc (2 : ℝ) x) :
    w168869 x t * t⁻¹ = x * t⁻¹ - 1 := by
  have w846707 := w960875 2 x t (by norm_num) hx ht
  rw [Set.uIcc_of_le hx] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold w168869
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma w812191 (x t : ℝ) (ht : t ∈ Set.uIcc (1 : ℝ) 2) :
    w168869 x t * (t ^ 2)⁻¹ = (x - 2) * (t⁻¹ + -(t ^ 2)⁻¹) := by
  have w846707 := w960875 1 2 t le_rfl (by norm_num) ht
  rw [Set.uIcc_of_le (by norm_num)] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold w168869
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma w760948 (x t : ℝ) (hx : 2 ≤ x) (ht : t ∈ Set.uIcc (2 : ℝ) x) :
    w168869 x t * (t ^ 2)⁻¹ = -(x * -(t ^ 2)⁻¹) - t⁻¹ := by
  have w846707 := w960875 2 x t (by norm_num) hx ht
  rw [Set.uIcc_of_le hx] at ht
  obtain ⟨h1, h2⟩ := ht
  unfold w168869
  split_ifs <;> first
    | (exfalso; linarith)
    | (have e : t = 1 := (by linarith); subst e; simp; done)
    | (have e : t = 2 := (by linarith); subst e; ring_nf; done)
    | (have e : t = 2 := (by linarith); subst e; field_simp; ring; done)
    | (field_simp; ring; done)
    | (field_simp; done)
    | (ring; done)

private lemma w540971 (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (1 : ℝ)..x, w168869 x t * t⁻¹ = x * Real.log x - 2 * (x - 1) * Real.log 2 := by
  have hc : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => w168869 x t * t⁻¹) volume a b := fun a b ha hab =>
    ((w590261 x hx).continuousOn.mul (w278567 a b ha hab)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 1 2 le_rfl (by norm_num))
    (hc 2 x (by norm_num) hx)]
  rw [intervalIntegral.integral_congr (fun t ht => w707899 x t ht),
    intervalIntegral.integral_congr (fun t ht => w811035 x t hx ht)]
  have d1 : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t => (x - 2) * (t - Real.log t)) ((x - 2) * (1 - t⁻¹)) t := fun t ht =>
    ((hasDerivAt_id' t).sub (Real.hasDerivAt_log (w960875 1 2 t le_rfl (by norm_num) ht))).const_mul
      (x - 2)
  have d2 : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => x * Real.log t - t) (x * t⁻¹ - 1) t := fun t ht =>
    ((Real.hasDerivAt_log (w960875 2 x t (by norm_num) hx ht)).const_mul x).sub (hasDerivAt_id' t)
  have w674330 : IntervalIntegrable (fun t : ℝ => (x - 2) * (1 - t⁻¹)) volume 1 2 :=
    (continuousOn_const.mul (continuousOn_const.sub
      (w278567 1 2 le_rfl (by norm_num)))).intervalIntegrable
  have w399631 : IntervalIntegrable (fun t : ℝ => x * t⁻¹ - 1) volume 2 x :=
    ((continuousOn_const.mul (w278567 2 x (by norm_num) hx)).sub
      continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1 w674330,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2 w399631]
  simp only [Real.log_one]
  ring

private lemma w386651 (x : ℝ) (hx : 2 ≤ x) :
    ∫ t in (1 : ℝ)..x, w168869 x t * (t ^ 2)⁻¹ = (x - 1) * Real.log 2 - Real.log x := by
  have hx0 : x ≠ 0 := by positivity
  have hc : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t => w168869 x t * (t ^ 2)⁻¹) volume a b := fun a b ha hab =>
    ((w590261 x hx).continuousOn.mul (w666455 a b ha hab)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc 1 2 le_rfl (by norm_num))
    (hc 2 x (by norm_num) hx)]
  rw [intervalIntegral.integral_congr (fun t ht => w812191 x t ht),
    intervalIntegral.integral_congr (fun t ht => w760948 x t hx ht)]
  have d1 : ∀ t ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt (fun t => (x - 2) * (Real.log t + t⁻¹)) ((x - 2) * (t⁻¹ + -(t ^ 2)⁻¹)) t :=
    fun t ht => by
      have h0 := w960875 1 2 t le_rfl (by norm_num) ht
      exact ((Real.hasDerivAt_log h0).add (hasDerivAt_inv h0)).const_mul (x - 2)
  have d2 : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun t => -(x * t⁻¹) - Real.log t) (-(x * -(t ^ 2)⁻¹) - t⁻¹) t :=
    fun t ht => by
      have h0 := w960875 2 x t (by norm_num) hx ht
      exact (((hasDerivAt_inv h0).const_mul x).neg).sub (Real.hasDerivAt_log h0)
  have w674330 : IntervalIntegrable (fun t : ℝ => (x - 2) * (t⁻¹ + -(t ^ 2)⁻¹)) volume 1 2 :=
    (continuousOn_const.mul ((w278567 1 2 le_rfl (by norm_num)).add
      (w666455 1 2 le_rfl (by norm_num)).neg)).intervalIntegrable
  have w399631 : IntervalIntegrable (fun t : ℝ => -(x * -(t ^ 2)⁻¹) - t⁻¹) volume 2 x :=
    ((continuousOn_const.mul (w666455 2 x (by norm_num) hx).neg).neg.sub
      (w278567 2 x (by norm_num) hx)).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d1 w674330,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d2 w399631]
  simp only [Real.log_one]
  rw [mul_inv_cancel₀ hx0]
  ring

theorem w705556 (x : ℝ) (hx : 2 ≤ x) : w262424 x 1 = ((x - 1) * (x - 2) / 2 : ℝ) := by
  rw [w348371 x hx 1 one_ne_zero (by norm_num)]
  have e : (1 : ℂ) + 1 = 2 := by norm_num
  rw [e]
  simp only [Complex.cpow_two]
  push_cast
  ring

theorem w746232 (x : ℝ) (hx : 2 ≤ x) :
    w262424 x 0 = (x * Real.log x - 2 * (x - 1) * Real.log 2 : ℝ) := by
  have key : Set.EqOn (fun t : ℝ => ((w168869 x t : ℝ) : ℂ) * (t : ℂ) ^ ((0 : ℂ) - 1))
      (fun t => ((w168869 x t * t⁻¹ : ℝ) : ℂ)) (Set.uIcc 1 x) := by
    intro t _
    simp only [zero_sub, Complex.cpow_neg_one, Complex.ofReal_mul, Complex.ofReal_inv]
  unfold w262424
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_ofReal, w540971 x hx]

theorem w446939 (x : ℝ) (hx : 2 ≤ x) :
    w262424 x (-1) = ((x - 1) * Real.log 2 - Real.log x : ℝ) := by
  have key : Set.EqOn (fun t : ℝ => ((w168869 x t : ℝ) : ℂ) * (t : ℂ) ^ ((-1 : ℂ) - 1))
      (fun t => ((w168869 x t * (t ^ 2)⁻¹ : ℝ) : ℂ)) (Set.uIcc 1 x) := by
    intro t _
    have e : (-1 : ℂ) - 1 = -2 := by norm_num
    simp only [e, Complex.cpow_neg, Complex.cpow_two, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_pow]
  unfold w262424
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_ofReal, w386651 x hx]

theorem w904804 (x : ℝ) (hx : 2 ≤ x) :
    0 ≤ x * Real.log x - 2 * (x - 1) * Real.log 2 ∧
      x * Real.log x - 2 * (x - 1) * Real.log 2 ≤ x * Real.log x ∧
      0 ≤ (x - 1) * Real.log 2 - Real.log x ∧ (x - 1) * Real.log 2 - Real.log x ≤ x := by
  have w079641 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have w585468 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have hx0 : 0 < x := by linarith
  have w922451 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have h1 : Real.log (2 / x) ≤ 2 / x - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div (by norm_num) hx0.ne'] at h1
  have hm := mul_le_mul_of_nonneg_left h1 hx0.le
  have e : x * (2 / x) = 2 := by field_simp
  have w860464 : x * Real.log 2 - x * Real.log x ≤ 2 - x := by
    have : x * (Real.log 2 - Real.log x) ≤ x * (2 / x) - x := by linarith [hm]
    linarith
  have h3 : Real.log (x / 2) ≤ x / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hx0.ne' (by norm_num)] at h3
  have p1 := mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)
  have p2 := mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ Real.log 2)
  have w042049 := mul_nonneg (sub_nonneg.2 hx) (by linarith : (0 : ℝ) ≤ Real.log 2 - 1 / 2)
  have w182631 := mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Real.log 2)
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

end v359570
end Core
end v648205
