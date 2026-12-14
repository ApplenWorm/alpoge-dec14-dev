module
public import P.M06398

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580

open w883580.v088177

theorem w615010 (B : ℕ) : 0 < w478834 B := by
  unfold w478834
  positivity

theorem w297279 (B : ℕ) : 1 ≤ w478834 B := by
  unfold w478834
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem w575736 {B : ℕ} (hB : 2 ≤ B) : w478834 B ≤ 7 / 3 := by
  unfold w478834
  have h2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem w112700 (B : ℕ) : 0 < w296632 B := by
  unfold w296632
  positivity

theorem w071737 (B : ℕ) : w478834 B * (1 / (2 * ((B : ℝ) + 5))) = w296632 B := by
  unfold w478834 w296632
  rw [div_mul_div_comm, mul_one, div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem w350636 (B₁ : ℕ) : (0 : ℝ) < w985889 B₁ := by
  unfold w985889
  positivity

theorem w265964 (m : ℕ) {wd r : ℝ} (w721472 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B) :
    0 < w615563 m wd r B := by
  unfold w615563
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  exact div_pos (mul_pos (mul_pos (mul_pos (w615010 B) (w350636 _)) hr) w721472) (by positivity)

theorem w510504 (m : ℕ) {wd r : ℝ} (w721472 : 0 < wd) (hr : 0 < r) {B : ℕ} (hB : 1 ≤ B)
    (μ : ℝ) :
    w478834 B * (2 * μ / w615563 m wd r B) = 4 * B * (μ / (r * wd)) / w985889 (w592532 m) := by
  unfold w615563
  have hg := (w615010 B).ne'
  have hW := (w350636 (w592532 m)).ne'
  have hB' : (B : ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem w081418 (γ e : ℝ) (N : ℕ) : w825613.v872073 (max γ 0) e N = w825613.v872073 γ e N := by
  unfold w825613.v872073
  rw [show w825613.v384309 (max γ 0) e = w825613.v384309 γ e from funext (w968725 γ e)]

theorem w167817 (γ : ℝ) (B N i : ℕ) :
    w478834 B * w825613.v872073 γ (1 / (2 * ((B : ℝ) + 5))) N i = w825613.v872073 (w478834 B * γ) (w296632 B) N i := by
  rw [← w071737 B, w725648 (w615010 B)]
  simp only [Pi.smul_apply, smul_eq_mul]

theorem w403481 (B : ℕ) : 0 ≤ Real.log (1 + 1 / (B : ℝ)) * (8 * w296632 B) :=
  mul_nonneg (Real.log_nonneg (by have : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
                                  linarith))
    (by linarith [w112700 B])

theorem w541776 (k : ℕ) (lam μ : ℝ) : w063852 k lam μ ≤ 1 - 2 * μ / lam := by
  unfold w063852
  have := min_le_left 1 (μ * k / lam)
  linarith

theorem w071445 (m k : ℕ) {wd r : ℝ} (w721472 : 0 < wd) (hr : 0 < r) (μ : ℝ) (i : ℕ) :
    w698318 m k wd r μ i ≤ w425379 (w592532 m) (μ / (r * wd)) i := by
  unfold w698318 w425379
  apply Finset.sum_le_sum
  intro B hB
  have hB1 : 1 ≤ B := le_trans (by norm_num) (Finset.mem_Icc.1 hB).1
  rw [mul_assoc, w167817]
  apply mul_le_mul_of_nonneg_left _ (w403481 B)
  apply w985931 _ _ _ i
  unfold w802698
  apply le_max_of_le_left
  have h1 := mul_le_mul_of_nonneg_left (w541776 k (w615563 m wd r B) μ) (w615010 B).le
  rw [mul_sub, mul_one, w510504 m w721472 hr hB1] at h1
  exact h1

theorem w436278 {m k : ℕ} {wd r j₀ μ : ℝ} (w721472 : 0 < wd) (hr : 0 < r) (w367731 : r ≤ 2)
    (hk : 2 * ((m : ℝ) * wd) ≤ k * j₀) (hμ : j₀ ≤ μ) (i : ℕ) :
    w698318 m k wd r μ i = w425379 (w592532 m) (μ / (r * wd)) i := by
  unfold w698318 w425379
  apply Finset.sum_congr rfl
  intro B hB
  have w347809 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) w347809
  have w536209 : B ≤ w592532 m := (Finset.mem_Icc.1 hB).2
  have w605702 := w265964 m w721472 hr hB1
  have hW : (w985889 (w592532 m) : ℝ) ≤ m := by
    have h3 : 1 ≤ m / 4 := by unfold w592532 at w536209; omega
    have : w985889 (w592532 m) ≤ m := by
      unfold w985889 w592532
      have := Nat.mul_div_le m 4
      omega
    exact_mod_cast this
  have w378092 : w615563 m wd r B ≤ μ * k := by
    have hB' : (2 : ℝ) ≤ B := by exact_mod_cast w347809
    have hg := w575736 w347809
    have hg0 := (w615010 B).le
    have h1 : w615563 m wd r B ≤ 2 * ((m : ℝ) * wd) := by
      unfold w615563
      rw [div_le_iff₀ (by positivity)]
      have w547309 : (0 : ℝ) ≤ w985889 (w592532 m) := (w350636 _).le
      have e1 : w478834 B * w985889 (w592532 m) ≤ 7 / 3 * m :=
        mul_le_mul hg hW w547309 (by norm_num)
      have e2 : w478834 B * w985889 (w592532 m) * r ≤ 7 / 3 * m * 2 :=
        mul_le_mul e1 w367731 hr.le (by positivity)
      have w694113 := mul_le_mul_of_nonneg_right e2 w721472.le
      have hmw : 0 ≤ (m : ℝ) * wd := by positivity
      have w033666 := mul_le_mul_of_nonneg_left hB' hmw
      linarith
    have h2 : (k : ℝ) * j₀ ≤ k * μ := mul_le_mul_of_nonneg_left hμ (by positivity)
    linarith
  have w159613 : min 1 (μ * k / w615563 m wd r B) = 1 :=
    min_eq_left ((one_le_div w605702).2 w378092)
  have w054073 : max (w478834 B * w063852 k (w615563 m wd r B) μ) 0 =
      w802698 (w592532 m) B (μ / (r * wd)) := by
    unfold w802698 w063852
    rw [w159613]
    congr 1
    rw [show 2 * (1 : ℝ) - 1 - 2 * μ / w615563 m wd r B = 1 - 2 * μ / w615563 m wd r B by ring, mul_sub,
      mul_one, w510504 m w721472 hr hB1]
  rw [mul_assoc, w167817, ← w081418, w054073]

theorem w080567 {m k : ℕ} {wd r μ : ℝ} (w721472 : 0 < wd) (hr : 0 < r) (hk : 1 ≤ k)
    (hμ : μ ≤ r * wd / (2 * k)) (i : ℕ) : w698318 m k wd r μ i = 0 := by
  unfold w698318
  apply Finset.sum_eq_zero
  intro B hB
  have w347809 : 2 ≤ B := (Finset.mem_Icc.1 hB).1
  have hB1 : 1 ≤ B := le_trans (by norm_num) w347809
  have w536209 : B ≤ w592532 m := (Finset.mem_Icc.1 hB).2
  have w605702 := w265964 m w721472 hr hB1
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w378092 : 2 * (r * wd) ≤ w615563 m wd r B := by
    unfold w615563
    have hB' : (0 : ℝ) < B := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hW : 4 * ((B : ℝ) + 1) ≤ w985889 (w592532 m) := by
      unfold w985889
      have : (B : ℝ) ≤ w592532 m := by exact_mod_cast w536209
      push_cast
      linarith
    have hg := w297279 B
    have hrw : 0 < r * wd := mul_pos hr w721472
    have e1 : 4 * ((B : ℝ) + 1) ≤ w478834 B * w985889 (w592532 m) := by
      nlinarith [(w350636 (w592532 m)).le]
    nlinarith
  have hneg : w063852 k (w615563 m wd r B) μ ≤ 0 := by
    unfold w063852
    have hm1 := min_le_right 1 (μ * k / w615563 m wd r B)
    rcases le_or_gt μ 0 with h0 | h0
    · have e1 : μ * k / w615563 m wd r B ≤ μ / w615563 m wd r B := by
        apply div_le_div_of_nonneg_right _ w605702.le
        nlinarith
      have e2 : μ / w615563 m wd r B ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 w605702.le
      have w694113 : 2 * μ / w615563 m wd r B = 2 * (μ / w615563 m wd r B) := by ring
      linarith
    · have e1 : μ * k ≤ r * wd / 2 := by
        have w306636 : (0 : ℝ) < k := by linarith
        rw [le_div_iff₀ (by positivity), mul_comm] at hμ
        nlinarith
      have e2 : μ * k / w615563 m wd r B ≤ 1 / 4 := by
        rw [div_le_iff₀ w605702]
        linarith
      have w694113 : 0 ≤ 2 * μ / w615563 m wd r B := div_nonneg (by linarith) w605702.le
      linarith
  have hle : w478834 B * w063852 k (w615563 m wd r B) μ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (w615010 B).le hneg
  rw [mul_assoc, w167817, w266053 hle (w112700 B).le]
  simp

theorem w685803 (m k : ℕ) (wd r μ : ℝ) (i : ℕ) : 0 ≤ w698318 m k wd r μ i := by
  unfold w698318
  apply Finset.sum_nonneg
  intro B _
  exact mul_nonneg (mul_nonneg (w403481 B) (w615010 B).le) (w808940 _ _ _ i)

theorem w261780 (m k : ℕ) (wd r μ : ℝ) : Antitone (w698318 m k wd r μ) := by
  intro i j hij
  unfold w698318
  apply Finset.sum_le_sum
  intro B _
  exact mul_le_mul_of_nonneg_left (w676772 _ _ _ hij) (mul_nonneg (w403481 B) (w615010 B).le)

theorem w410597 (m k : ℕ) (wd r : ℝ) (i : ℕ) : Measurable fun μ : ℝ => w698318 m k wd r μ i := by
  unfold w698318
  apply Continuous.measurable
  apply continuous_finsetSum
  intro B _
  apply continuous_const.mul
  apply (w259939 _ _ _).comp
  unfold w063852
  fun_prop

end w883580
