import Mathlib
import P.M15326

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w997988

open Complex Set Filter Topology Metric

theorem w786332 : w733392.w556726.A.w771482 := by
  intro φ Y M ε n hodd w981415 hε hd hper hM w925635 t ht
  obtain ⟨p, hp⟩ := hodd
  have hn : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) w981415
  have w646646 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp; linarith))
  have w846610 : closure (im ⁻¹' Ioo (-Y) Y) = {t : ℂ | |t.im| ≤ Y} := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
    ext z; simp [abs_le]
  have hUo : IsOpen (im ⁻¹' Ioo (-Y) Y) := isOpen_Ioo.preimage continuous_im
  have hUS : im ⁻¹' Ioo (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by rw [← w846610]; exact subset_closure
  have w308868 : Differentiable ℂ (w613658 φ p n) := by unfold w613658 w242118; fun_prop
  have w361782 : Differentiable ℂ (w840681 n) := fun z => (w253641 n z).differentiableAt
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, g = fun w => φ w - w613658 φ p n w := ⟨_, rfl⟩
  have hgd : DifferentiableOn ℂ g (im ⁻¹' Ioo (-Y) Y) := by
    rw [hg]; exact (hd.mono hUS).sub w308868.differentiableOn
  have w783857 : ContinuousOn g (closure (im ⁻¹' Ioo (-Y) Y)) := by
    rw [w846610, hg]; exact hd.continuousOn.sub w308868.continuous.continuousOn
  have w818328 : ∀ w : ℂ, |w.im| ≤ Y → g (w + 1) = g w := by
    intro w hw; rw [hg]; simp only [w417983, hper w hw]
  have w513578 : ∀ z, w840681 n z = 0 → g z = 0 := by
    intro z hz; rw [hg]; exact (w159093 φ hp hY.le hper hz).1
  have w453528 : ∀ z, w840681 n z = 0 → z ∈ im ⁻¹' Ioo (-Y) Y := by
    intro z hz
    have := (w159093 φ hp hY.le hper hz).2
    simp only [mem_preimage, mem_Ioo, this]; constructor <;> linarith
  have w579418 : ∀ z ∈ im ⁻¹' Ioo (-Y) Y, w840681 n z = 0 → g z = 0 ∧ deriv (w840681 n) z ≠ 0 :=
    fun z _ hz => ⟨w513578 z hz, w824557 hn hz⟩
  have hout : ∀ z ∈ closure (im ⁻¹' Ioo (-Y) Y), z ∉ im ⁻¹' Ioo (-Y) Y → w840681 n z ≠ 0 :=
    fun z _ hz h0 => hz (w453528 z h0)
  have w134881 := w063640 hUo hgd w361782 w783857 w579418 hout
  have hcont : ContinuousOn (w972899 g (w840681 n)) {t : ℂ | |t.im| ≤ Y} := w846610 ▸ w134881.continuousOn
  have hanti : ∀ u : ℂ, |u.im| ≤ Y → w972899 g (w840681 n) (u + 1) = - w972899 g (w840681 n) u := by
    intro u hu
    by_cases hs0 : w840681 n u = 0
    · have w459517 := w453528 u hs0
      have hs1 : w840681 n (u + 1) = 0 := by rw [w830328 hp, hs0, neg_zero]
      rw [w516515 hs1, w516515 hs0]
      have w375690 : deriv g (u + 1) = deriv g u := by
        rw [← deriv_comp_add_const]
        apply Filter.EventuallyEq.deriv_eq
        filter_upwards [hUo.mem_nhds w459517] with x hx
        exact w818328 x (hUS hx)
      rw [w375690, w700391 hp, div_neg]
    · have hs1 : w840681 n (u + 1) ≠ 0 := by rw [w830328 hp]; exact neg_ne_zero.2 hs0
      rw [w759559 hs1, w759559 hs0,           w818328 u hu, w830328 hp, div_neg]
  have w755631 : ∀ m : ℕ, ∀ u : ℂ, |u.im| ≤ Y → ‖w972899 g (w840681 n) (u + m)‖ = ‖w972899 g (w840681 n) u‖ := by
    intro m
    induction m with
    | zero => intro u _; simp
    | succ k ih =>
      intro u hu
      have hk : |(u + (k : ℂ)).im| ≤ Y := by simpa using hu
      rw [Nat.cast_succ, ← add_assoc, hanti _ hk, norm_neg, ih u hu]

  obtain ⟨w702044, w594884⟩ : ∃ w702044 : ℝ, ∀ z ∈ (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y), ‖w972899 g (w840681 n) z‖ ≤ w702044 := by
    have w252283 : re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y ⊆ {t : ℂ | |t.im| ≤ Y} := by
      intro z hz; simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      show |z.im| ≤ Y
      exact abs_le.2 hz.2
    have w056709 : IsCompact (re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y) := by
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_Icc.preimage continuous_re).inter (isClosed_Icc.preimage continuous_im)) ?_
      refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1 + Y)).subset ?_
      intro z hz
      simp only [mem_inter_iff, mem_preimage, mem_Icc] at hz
      rw [mem_closedBall, dist_zero_right]
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have h1 : |z.re| ≤ 1 := abs_le.2 ⟨by linarith, hz.1.2⟩
      have h2 : |z.im| ≤ Y := abs_le.2 hz.2
      linarith
    exact w056709.exists_bound_of_continuousOn (hcont.mono w252283)
  have hbound : ∀ z : ℂ, |z.im| ≤ Y → ‖w972899 g (w840681 n) z‖ ≤ w702044 := by
    intro z hz
    have w333658 : z - (⌊z.re⌋ : ℂ) ∈ re ⁻¹' Icc 0 1 ∩ im ⁻¹' Icc (-Y) Y := by
      have h1 := Int.floor_le z.re
      have h2 := Int.lt_floor_add_one z.re
      simp only [mem_inter_iff, mem_preimage, mem_Icc, Complex.sub_re, Complex.sub_im,
        Complex.intCast_re, Complex.intCast_im, sub_zero]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.1 hz⟩
    have w762903 : |(z - (⌊z.re⌋ : ℂ)).im| ≤ Y := by simpa using hz
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg ⌊z.re⌋
    · have : z = (z - (⌊z.re⌋ : ℂ)) + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [this, w755631 m _ w762903]; exact w594884 _ w333658
    · have : z - (⌊z.re⌋ : ℂ) = z + (m : ℂ) := by rw [hm]; push_cast; ring
      rw [← w755631 m z hz, ← this]; exact w594884 _ w333658
  have w800729 : 0 < Real.sinh (Real.pi * n * Y) := Real.sinh_pos_iff.2 (by positivity)
  have w340201 : ∀ z : ℂ, |z.im| = Y →
      ‖w972899 g (w840681 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have w800715 := w027114 n z
    have habs : |Real.sinh (Real.pi * n * z.im)| = Real.sinh (Real.pi * n * Y) := by
      rcases abs_eq (hY.le) |>.1 hz with h | h
      · rw [h, abs_of_pos w800729]
      · rw [h, mul_neg, Real.sinh_neg, abs_neg, abs_of_pos w800729]
    rw [habs] at w800715
    have hs0 : w840681 n z ≠ 0 := by intro h0; rw [h0, norm_zero] at w800715; linarith
    rw [w759559 hs0, norm_div]
    have w101753 : ‖g z‖ ≤ M + n * ε * Real.exp (Real.pi * n * Y) := by
      rw [hg]
      have h1 := norm_sub_le (φ z) (w613658 φ p n z)
      have h2 := hM z (le_of_eq hz)
      have h3 := w259023 φ hp w925635 z
      have h4 : Real.exp (2 * Real.pi * p * |z.im|) ≤ Real.exp (Real.pi * n * Y) := by
        apply Real.exp_le_exp.2
        rw [hz]
        have : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
        rw [this]; nlinarith [Real.pi_pos]
      have h5 : n * ε * Real.exp (2 * Real.pi * p * |z.im|) ≤ n * ε * Real.exp (Real.pi * n * Y) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      simp only
      linarith
    have hA : 0 ≤ M + n * ε * Real.exp (Real.pi * n * Y) := le_trans (norm_nonneg _) w101753
    rw [div_le_div_iff₀ (by linarith) w800729]
    nlinarith [norm_nonneg (g z), mul_le_mul_of_nonneg_left w800715 hA]
  have hPL : ∀ z : ℂ, |z.im| ≤ Y →
      ‖w972899 g (w840681 n) z‖ ≤ (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
    intro z hz
    have hz' := abs_le.1 hz
    refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) w134881 ?_ ?_ ?_ hz'.1 hz'.2
    · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
      simp only [zero_mul, Real.exp_zero]
      refine Asymptotics.IsBigO.of_bound w702044 ?_
      filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with w hw
      rw [norm_one, mul_one]; exact hbound w (hUS hw)
    · intro w hw; exact w340201 w (by rw [hw, abs_neg, abs_of_pos hY])
    · intro w hw; exact w340201 w (by rw [hw, abs_of_pos hY])

  have htS : |t.im| ≤ Y := ht.trans w981415
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    have := (le_div_iff₀ hnR).1 ht; linarith
  have w430188 : φ t = w613658 φ p n t + w840681 n t * w972899 g (w840681 n) t := by
    rw [w567395 (w513578 t), hg]; ring
  have w717004 : ‖w613658 φ p n t‖ ≤ 24 * n * ε := by
    refine (w259023 φ hp w925635 t).trans ?_
    have h1 : Real.exp (2 * Real.pi * p * |t.im|) ≤ Real.exp Real.pi := by
      apply Real.exp_le_exp.2
      have hnn : (n : ℝ) = 2 * p + 1 := by rw [hp]; push_cast; ring
      have : (2 * p : ℝ) * |t.im| ≤ 1 := by rw [hnn] at hnt; nlinarith [abs_nonneg t.im]
      nlinarith [Real.pi_pos]
    have h2 := w226461
    calc n * ε * Real.exp (2 * Real.pi * p * |t.im|) ≤ n * ε * 24 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 24 * n * ε := by ring
  have hst : ‖w840681 n t‖ ≤ 12 := by
    refine (w670535 n t).trans (le_trans (Real.cosh_le_cosh.2 ?_) w516779)
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hnR]
    nlinarith [Real.pi_pos]
  have w774704 := hPL t htS
  rw [w430188]
  calc ‖w613658 φ p n t + w840681 n t * w972899 g (w840681 n) t‖
      ≤ ‖w613658 φ p n t‖ + ‖w840681 n t‖ * ‖w972899 g (w840681 n) t‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 24 * n * ε + 12 * ((M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)) :=
        add_le_add w717004 (mul_le_mul hst w774704 (norm_nonneg _) (by norm_num))
    _ = 24 * n * ε + 12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y) := by
        rw [mul_div_assoc]

end w733392.w556726.w997988

namespace w733392.w556726

theorem w592416 : w733392.w556726.A.w771482 := w733392.w556726.w997988.w786332

end w733392.w556726
