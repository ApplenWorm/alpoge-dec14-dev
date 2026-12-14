import Mathlib
import P.M33870
import P.M62015
import P.M01456
import P.M67446
import P.M63569
import P.M47995
import P.M73018
import P.M20261
import P.M11272

namespace v648205
namespace Core

open Complex

theorem w312254 (F : ℂ → ℂ) (g : ℂ → ℂ) : ‖w413046 F g‖ ≤ w591037 F (fun ρ => ‖g ρ‖) := by
  unfold w413046 w591037
  have hn : ∀ ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ =
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖ := by
    intro ρ; rw [norm_mul, Complex.norm_natCast]
  by_cases hs : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖g ρ‖)
  · calc _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, ‖(analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ‖ :=
          norm_tsum_le_tsum_norm (by simpa only [hn] using hs)
      _ = _ := by simp only [hn]
  · have h2 : ¬ Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
        (analyticOrderNatAt F (ρ : ℂ) : ℂ) * g ρ) := by
      intro h; apply hs
      have := summable_norm_iff.mpr h
      simpa only [hn] using this
    rw [tsum_eq_zero_of_not_summable h2, norm_zero]
    exact tsum_nonneg (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

theorem w067239 (ρ : ℂ) (hρ : ρ.re = 1 / 2) :
    1 / ‖ρ * (ρ + 1)‖ ≤ 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by
  rw [norm_mul]
  have hA : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hρ]; ring
  have hB : ‖ρ + 1‖ ^ 2 = 9 / 4 + ρ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, hρ]
    simp only [Complex.one_re, Complex.one_im]; ring
  have w671926 : 0 < ‖ρ‖ := by
    apply norm_pos_iff.mpr; intro h; rw [h] at hρ; norm_num at hρ
  have hB0 : 0 < ‖ρ + 1‖ := by
    apply norm_pos_iff.mpr; intro h
    have := congrArg Complex.re h
    rw [Complex.add_re, hρ, Complex.one_re, Complex.zero_re] at this; norm_num at this
  have hD : 0 < (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 := by positivity
  have hAB : (‖ρ‖ * ‖ρ + 1‖) ^ 2 = (1 / 4 + ρ.im ^ 2) * (9 / 4 + ρ.im ^ 2) := by
    rw [mul_pow, hA, hB]
  have key : (3 / 2 : ℝ) ^ 2 + ρ.im ^ 2 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by
    by_contra hcon
    push Not at hcon
    have h0 : 0 ≤ 3 * (‖ρ‖ * ‖ρ + 1‖) := by positivity
    have := mul_self_lt_mul_self h0 hcon
    nlinarith [sq_nonneg ρ.im, mul_nonneg (sq_nonneg ρ.im) (sq_nonneg ρ.im)]
  calc 1 / (‖ρ‖ * ‖ρ + 1‖) ≤ 3 / ((3 / 2 : ℝ) ^ 2 + ρ.im ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) hD]; linarith
    _ = 2 * ((3 / 2) / ((3 / 2) ^ 2 + ρ.im ^ 2)) := by ring

theorem w724211 (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ) (hQ : 1 ≤ Q)
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((a + b : ℕ) : ℝ) * ArithmeticFunction.vonMangoldt n) :
    (w736482 m a b Q 2 - LSeries c 2).re ≤
      Real.log Q / 2 + 3 / 2 * (m : ℝ) + 3 / 2 * ((a + b : ℕ) : ℝ) := by
  have h2 : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  have h3 : ((3 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 + 1 := by push_cast; ring
  have hA := w251197 2 0 le_rfl (by norm_num)
  have hB := w251197 3 0 (by norm_num) le_rfl
  rw [h2] at hA
  rw [h3] at hB
  simp only [abs_zero, zero_add] at hA hB
  have hL := w318256 c _ hc 2 (by norm_num)
  have w445080 : -(LSeries c 2).re ≤ ‖LSeries c 2‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  have w463900 := Real.log_two_lt_d9
  have hab : ((a + b : ℕ) : ℝ) = a + b := by push_cast; ring
  have e : (w736482 m a b Q 2 - LSeries c 2).re = 3 / 2 * (m : ℝ) + Real.log Q / 2 +
      (a : ℝ) * (logDeriv Gammaℝ 2).re + (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re -
        (LSeries c 2).re := by
    unfold w736482
    have em : (m : ℂ) * (1 / 2 + 1 / (2 - 1)) = ((3 / 2 * (m : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    have eq : (Real.log Q : ℂ) / 2 = ((Real.log Q / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [em, eq, Complex.sub_re, Complex.add_re, Complex.add_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_re, ← Complex.ofReal_natCast a,
      ← Complex.ofReal_natCast b, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rw [e]
  have ha : (a : ℝ) * (logDeriv Gammaℝ 2).re ≤ (a : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  have hb : (b : ℝ) * (logDeriv Gammaℝ (2 + 1)).re ≤ (b : ℝ) * (Real.log 2 / 2) :=
    mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)
  have ha' : (a : ℝ) * Real.log 2 ≤ (a : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have hb' : (b : ℝ) * Real.log 2 ≤ (b : ℝ) * 0.7 :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  rw [hab] at hL ⊢
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have w055743 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  linarith

private theorem w360549 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q : ℝ)
    (hF : w923874 F c m a b Q) (x : ℝ) (hx : 2 ≤ x) :
    ‖w413046 F (w262424 x)‖ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
      w591037 F (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) := by
  obtain ⟨hd, hg, hz, -, -, -⟩ := hF
  set K : ℝ := x ^ (3 / 2 : ℝ) + 4 * x with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  set h : ℂ → ℝ := fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)
    with hh
  have h0 : ∀ ρ, 0 ≤ h ρ := fun ρ => by simp only [hh]; positivity
  have h2 : F 2 ≠ 0 := by
    intro h2; have := hz 2 h2; norm_num at this
  have hbound : ∀ ρ : ℂ, F ρ = 0 → ‖((h ρ : ℝ) : ℂ)‖ ≤ 10 * (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) := by
    intro ρ hρ
    have w795422 := hz ρ hρ
    rw [Complex.norm_real, Real.norm_of_nonneg (h0 ρ)]
    have hn : ‖ρ‖ ^ 2 = 1 / 4 + ρ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, w795422]; ring
    have h1 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) ≤ (1 + ‖ρ‖) ^ (-(7 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ρ]) (by norm_num)
    have hp : 0 < (1 + ‖ρ‖) ^ 2 := by positivity
    have h3 : (1 + ‖ρ‖) ^ (-(2 : ℝ)) = 1 / (1 + ‖ρ‖) ^ 2 := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two, one_div]
    have w238492 : 0 < ((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2 := by positivity
    have h4 : h ρ ≤ 10 * (1 / (1 + ‖ρ‖) ^ 2) := by
      simp only [hh]
      rw [div_le_iff₀ w238492, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hp]
      nlinarith [norm_nonneg ρ, sq_nonneg (‖ρ‖ - 1), sq_nonneg ρ.im]
    rw [h3] at h1
    nlinarith
  have hsC := w852740 F hd hg 2 h2 (fun ρ => ((h ρ : ℝ) : ℂ)) 10 hbound
  have w048101 : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    rw [← Complex.summable_ofReal]
    refine hsC.congr (fun ρ => ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
  have w220495 : ∀ ρ : {ρ : ℂ // F ρ = 0}, (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖w262424 x ρ‖ ≤
      2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) := by
    intro ρ
    have w795422 := hz ρ ρ.2
    have e1 := w910726 x hx ρ w795422
    have e2 := w067239 ρ w795422
    have w694113 : 2 * ((3 / 2) / ((3 / 2) ^ 2 + (ρ : ℂ).im ^ 2)) = 2 * h ρ := by
      simp only [hh]; norm_num
    have w033666 : ‖w262424 x ρ‖ ≤ 2 * K * h ρ := by
      calc ‖w262424 x ρ‖ ≤ K / ‖(ρ : ℂ) * (ρ + 1)‖ := e1
        _ = K * (1 / ‖(ρ : ℂ) * (ρ + 1)‖) := by ring
        _ ≤ K * (2 * h ρ) := by rw [← w694113]; exact mul_le_mul_of_nonneg_left e2 hK0
        _ = 2 * K * h ρ := by ring
    have := mul_le_mul_of_nonneg_left w033666
      (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt F (ρ : ℂ)))
    calc _ ≤ _ := this
      _ = _ := by ring
  have hsL : Summable (fun ρ : {ρ : ℂ // F ρ = 0} =>
      (analyticOrderNatAt F (ρ : ℂ) : ℝ) * ‖w262424 x ρ‖) :=
    Summable.of_nonneg_of_le (fun ρ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) w220495
      (w048101.mul_left (2 * K))
  calc ‖w413046 F (w262424 x)‖ ≤ w591037 F (fun ρ => ‖w262424 x ρ‖) := w312254 F _
    _ ≤ ∑' ρ : {ρ : ℂ // F ρ = 0}, 2 * K * ((analyticOrderNatAt F (ρ : ℂ) : ℝ) * h ρ) :=
        Summable.tsum_le_tsum w220495 hsL (w048101.mul_left _)
    _ = 2 * K * w591037 F h := by rw [tsum_mul_left]; rfl

theorem w940770 {ι : Type*} (S : Finset ι) (F : ι → ℂ → ℂ) (c : ι → ℕ → ℂ)
    (m a b : ι → ℕ) (Q : ι → ℝ)
    (hF : ∀ j ∈ S, w923874 (F j) (c j) (m j) (a j) (b j) (Q j))
    (hsym : v783835 (fun s => ∏ j ∈ S, F j s)) (x : ℝ) (hx : 2 ≤ x) :
    ∑ j ∈ S, ‖w413046 (F j) (w262424 x)‖ ≤
      (x ^ (3 / 2 : ℝ) + 4 * x) *
        (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
  have hd := w525628 S F c m a b Q hF hsym 2 0 (by norm_num)
  have e : ((2 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = 2 := by simp
  rw [e] at hd
  calc ∑ j ∈ S, ‖w413046 (F j) (w262424 x)‖
      ≤ ∑ j ∈ S, 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          w591037 (F j) (fun ρ => ((2 : ℝ) - 1 / 2) / (((2 : ℝ) - 1 / 2) ^ 2 + (ρ.im - 0) ^ 2)) :=
        Finset.sum_le_sum (fun j hj =>
          w360549 (F j) (c j) (m j) (a j) (b j) (Q j) (hF j hj) x hx)
    _ = 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (w736482 (m j) (a j) (b j) (Q j) 2 - LSeries (c j) 2).re := by
        rw [← Finset.mul_sum, hd]
    _ ≤ 2 * (x ^ (3 / 2 : ℝ) + 4 * x) *
          ∑ j ∈ S, (Real.log (Q j) / 2 + 3 / 2 * (m j : ℝ) + 3 / 2 * ((a j + b j : ℕ) : ℝ)) := by
        gcongr with j hj
        obtain ⟨-, -, -, hQ, hc, -⟩ := hF j hj
        exact w724211 (c j) (m j) (a j) (b j) (Q j) hQ hc
    _ = (x ^ (3 / 2 : ℝ) + 4 * x) *
          (∑ j ∈ S, Real.log (Q j) + 3 * ∑ j ∈ S, ((a j + b j + m j : ℕ) : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        push_cast; ring

end Core
end v648205
