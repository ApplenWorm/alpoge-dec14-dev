import Mathlib
import P.M97975
import P.M11087
import P.M36421

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric
open scoped MatrixGroups

noncomputable section

theorem w556472 (u : ℂ) (y : ℝ) :
    w221971 (u + Complex.I * y) = (Real.exp (-2 * Real.pi * y) : ℂ) * w221971 u := by
  unfold w221971
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination (2 * (Real.pi : ℂ) * (y : ℂ)) * Complex.I_mul_I

theorem w523493 {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ y : ℝ, Y ≤ y → Real.exp (-2 * Real.pi * y) < ε := by
  obtain ⟨Y, w597482, hY⟩ := w803120 hε
  refine ⟨Y, w597482, fun y hy => ?_⟩
  have h := hY (Complex.I * y) (by simpa using hy)
  rwa [w682405, show (Complex.I * (y : ℂ)).im = y by simp] at h

theorem w283966 (q : ℂ) (hq : q ≠ 0) (c : ℕ) :
    w221971 (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) = q := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have w463900 : Complex.log q = (Real.log ‖q‖ : ℂ) + (q.arg : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im]
  have key : 2 * (Real.pi : ℂ) * Complex.I * (((q.arg / (2 * Real.pi) + c : ℝ) : ℂ) +
      Complex.I * ((-Real.log ‖q‖ / (2 * Real.pi) : ℝ) : ℂ)) =
      Complex.log q + (c : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [w463900]
    push_cast
    field_simp
    linear_combination (-(Real.log ‖q‖ : ℂ)) * Complex.I_mul_I
  unfold w221971
  rw [key, Complex.exp_add, Complex.exp_log hq, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem w167525 {q : ℂ} (hq : q ≠ 0) :
    ∃ u : ℂ, w221971 u = q ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ u.im = -Real.log ‖q‖ / (2 * Real.pi) := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have h1 := Complex.neg_pi_lt_arg q
  have h2 := Complex.arg_le_pi q
  by_cases ha : q.arg < 0
  · refine ⟨_, w283966 q hq 1, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : -(1 / 2 : ℝ) < q.arg / (2 * Real.pi) := by
        rw [lt_div_iff₀ hπ]; linarith
      linarith
    · have : q.arg / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos ha hπ
      linarith
    · ring
  · refine ⟨_, w283966 q hq 0, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im,
      Complex.mul_im] <;> push_cast
    · have : 0 ≤ q.arg / (2 * Real.pi) := div_nonneg (not_lt.mp ha) hπ.le
      linarith
    · have : q.arg / (2 * Real.pi) ≤ 1 / 2 := by
        rw [div_le_iff₀ hπ]; linarith
      linarith
    · ring

theorem w333025 (e : ℕ+) {f : v129527} (hf : f ≠ 0) : w444202 e f ≠ 0 := by
  intro h
  obtain ⟨g, hg, hfg, -⟩ := w686204.v153612 f
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), v688623 f (s ^ (e : ℕ)) = 0 := by
    have h0 := w686204.w991199 e f
    rw [h] at h0
    filter_upwards [h0.symm.trans w879607] with s hs using hs
  have h2 : ∀ᶠ s in 𝓝 (0 : ℂ), g (s ^ (e : ℕ)) = 0 := by
    filter_upwards [h1, (w686204.w075565 e (PNat.ne_zero e)).eventually hfg] with s h1 h2
    rw [← h2]
    exact h1
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h3 | h3
  · exact hf (w686204.w939827 f (hfg.trans h3))
  · have h4 := (w686204.w989685 e (PNat.ne_zero e)).eventually h3
    obtain ⟨s, hs1, w344415⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and h4).exists
    exact w344415 hs1

theorem w679839 {n : ℕ} (φ : Fin n → ℂ → ℂ)
    (hB : ∀ k, ∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B)
    (hY : ∀ k, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ (φ k q).im) :
    ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im := by
  classical
  choose w760178 w421561 using hB
  choose w292559 w071316 w960916 using hY
  obtain ⟨B, hB⟩ := w096738 Finset.univ w760178
  let s : Finset ℝ := insert 1 (Finset.univ.image w292559)
  have hs : s.Nonempty := Finset.insert_nonempty _ _
  refine ⟨B, s.min' hs, ?_, fun k q hq =>
    ⟨(w421561 k q hq).trans (hB k (Finset.mem_univ _)), ?_⟩⟩
  · rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · rw [h]
      exact one_pos
    · obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      rw [← hk]
      exact w071316 k
  · exact (s.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))).trans (w960916 k q hq)

def w415415 {n : ℕ} (e : Fin n → ℕ) (φ : Fin n → ℂ → ℂ)
    (hd : ∀ k, DifferentiableOn ℂ (φ k) (ball 0 1))
    (hb : ∃ B y : ℝ, 0 < y ∧ ∀ k, ∀ q ∈ ball (0 : ℂ) 1, ‖φ k q‖ ≤ B ∧ y ≤ (φ k q).im) :
    w558414 n where
  e := e
  φ := φ
  B := Classical.choose hb
  w253539 := Classical.choose (Classical.choose_spec hb)
  diff := hd
  bound := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).1
  w973946 := (Classical.choose_spec (Classical.choose_spec hb)).1
  w134588 := fun k q hq => ((Classical.choose_spec (Classical.choose_spec hb)).2 k q hq).2

theorem w873230 (φ : v129527) (e' : ℕ) (h : 0 < e' ∨ 0 < (ev φ).im) :
    ∃ w236140 : ℝ, ∀ w223984 : ℝ, w236140 ≤ w223984 →
      DifferentiableOn ℂ (fun q => (e' : ℂ) * (Complex.I * w223984) +
        v688623 φ ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)) (ball 0 1) ∧
      (∃ B : ℝ, ∀ q ∈ ball (0 : ℂ) 1, ‖(e' : ℂ) * (Complex.I * w223984) +
        v688623 φ ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)‖ ≤ B) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ q ∈ ball (0 : ℂ) 1, c ≤ ((e' : ℂ) * (Complex.I * w223984) +
        v688623 φ ((Real.exp (-2 * Real.pi * w223984) : ℂ) * q)).im := by
  obtain ⟨g, hg, hfg, -⟩ := w686204.v153612 φ
  set w579066 := v688623 φ 0 with w747560
  have hw0 : w579066 = ev φ := (w686204.w891997 φ).symm
  set δ : ℝ := if e' = 0 then w579066.im / 2 else 1 with hδ
  have w082940 : 0 < δ := by
    simp only [hδ]
    split_ifs with he
    · rcases h with h | h
      · omega
      · rw [hw0]
        linarith
    · exact one_pos
  have hdiff : ∀ᶠ x in 𝓝 (0 : ℂ), DifferentiableAt ℂ (v688623 φ) x := by
    filter_upwards [hfg.eventuallyEq_nhds, hg.eventually_analyticAt] with x h1 h2
    exact h2.differentiableAt.congr_of_eventuallyEq h1
  have hcont : ∀ᶠ x in 𝓝 (0 : ℂ), ‖v688623 φ x - w579066‖ < δ := by
    have hc0 : ContinuousAt (v688623 φ) 0 := hdiff.self_of_nhds.continuousAt
    filter_upwards [hc0.eventually (Metric.ball_mem_nhds w579066 w082940)] with x hx
    rwa [dist_eq_norm] at hx
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hcont)
  obtain ⟨w194805, -, w939600⟩ := w523493 (lt_min hr one_pos)
  refine ⟨max w194805 (|w579066.im| + 2), fun w223984 hy1 => ?_⟩
  set w288486 := Real.exp (-2 * Real.pi * w223984) with w175240
  have w653026 : w288486 < min r 1 := w939600 w223984 (le_trans (le_max_left _ _) hy1)
  have w401770 : 0 < w288486 := Real.exp_pos _
  have hmem : ∀ q ∈ ball (0 : ℂ) 1, dist ((w288486 : ℂ) * q) 0 < r := by
    intro q hq
    rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos w401770]
    rw [mem_ball, dist_zero_right] at hq
    have : w288486 * ‖q‖ ≤ w288486 * 1 := mul_le_mul_of_nonneg_left hq.le w401770.le
    linarith [min_le_left r 1]
  refine ⟨?_, ⟨‖(e' : ℂ) * (Complex.I * w223984)‖ + ‖w579066‖ + δ, fun q hq => ?_⟩, ⟨δ, w082940, fun q hq => ?_⟩⟩
  · intro q hq
    have h1 := (hball (hmem q hq)).1
    exact ((differentiableAt_const _).add
      (h1.comp q (differentiableAt_id.const_mul _))).differentiableWithinAt
  · have h2 := (hball (hmem q hq)).2
    have h3 : ‖v688623 φ ((w288486 : ℂ) * q)‖ ≤ ‖w579066‖ + ‖v688623 φ ((w288486 : ℂ) * q) - w579066‖ := norm_le_insert' _ _
    calc ‖(e' : ℂ) * (Complex.I * w223984) + v688623 φ ((w288486 : ℂ) * q)‖
        ≤ ‖(e' : ℂ) * (Complex.I * w223984)‖ + ‖v688623 φ ((w288486 : ℂ) * q)‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have h2 := (hball (hmem q hq)).2
    have h3 : |(v688623 φ ((w288486 : ℂ) * q) - w579066).im| ≤ ‖v688623 φ ((w288486 : ℂ) * q) - w579066‖ :=
      Complex.abs_im_le_norm _
    have w588651 : ((e' : ℂ) * (Complex.I * w223984) + v688623 φ ((w288486 : ℂ) * q)).im =
        e' * w223984 + (v688623 φ ((w288486 : ℂ) * q)).im := by simp
    rw [w588651]
    have h4 : w579066.im - δ ≤ (v688623 φ ((w288486 : ℂ) * q)).im := by
      have h5 := neg_abs_le (v688623 φ ((w288486 : ℂ) * q) - w579066).im
      rw [Complex.sub_im] at h5 h3
      linarith
    by_cases he : e' = 0
    · have w472162 : δ = w579066.im / 2 := by simp only [hδ, if_pos he]
      rw [w472162] at h4 ⊢
      rw [he]
      simp only [Nat.cast_zero, zero_mul,      zero_add]
      linarith
    · have w472162 : δ = 1 := by simp only [hδ, if_neg he]
      rw [w472162] at h4 ⊢
      have he1 : (1 : ℝ) ≤ e'     := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
      have hy : |w579066.im| + 2 ≤ w223984 := le_trans (le_max_right _ _) hy1
      have hy0 : 0 ≤ w223984 := by linarith [abs_nonneg w579066.im]
      nlinarith [neg_abs_le w579066.im, mul_le_mul_of_nonneg_right he1 hy0]

end

end w099071.P.w171634
