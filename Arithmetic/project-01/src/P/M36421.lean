import Mathlib
import P.M98368
import P.M60410
import P.M40863

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P

open Filter Topology

noncomputable section

namespace w686204

theorem w977888 (u : ℂ) : w221971 u ≠ 0 := Complex.exp_ne_zero _

theorem w232222 (a b : ℂ) : w221971 (a + b) = w221971 a * w221971 b := by
  unfold w221971
  rw [mul_add, Complex.exp_add]

theorem w809623 (n : ℕ) (u : ℂ) : w221971 ((n : ℂ) * u) = w221971 u ^ n := by
  unfold w221971
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem w054377 {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝 (0 : ℂ), P s) :
    ∃ w279962 : ℝ, ∀ u : ℂ, w279962 ≤ u.im → P (w221971 u) := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨-Real.log ε / (2 * Real.pi) + 1, fun u hu => hball ?_⟩
  rw [dist_zero_right, w682405]
  have hpos : 0 < 2 * Real.pi := by positivity
  have h1 : -Real.log ε / (2 * Real.pi) < u.im := by linarith
  rw [div_lt_iff₀ hpos] at h1
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp (Real.log ε) :=
        Real.exp_lt_exp.mpr (by linarith)
    _ = ε := Real.exp_log hε

theorem w548898 {P : ℂ → Prop} (hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ w279962 : ℝ, ∀ u : ℂ, w279962 ≤ u.im → P (w221971 u) := by
  obtain ⟨w279962, hY⟩ := w054377 (eventually_nhdsWithin_iff.mp hP)
  exact ⟨w279962, fun u hu => hY u hu (w977888 u)⟩

theorem w989685 (N : ℕ) (hN : N ≠ 0) :
    Tendsto (fun s : ℂ => s ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (w075565 N hN).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact pow_ne_zero N hs

theorem w162685 (a b : ℂ → ℂ) (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (w156631 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), b z = 0) :
    (∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), a s / b s = y s) ∨
      ∃ y : ℂ → ℂ, AnalyticAt ℂ y 0 ∧ y 0 = 0 ∧
        ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ a s / b s = (y s)⁻¹ := by
  obtain ⟨q, ub, w108786, w216412, hbq⟩ := hb.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w156631
  have w122337 : ∀ᶠ s in 𝓝 (0 : ℂ), ub s ≠ 0 := w108786.continuousAt.eventually_ne w216412
  by_cases w852336 : ∀ᶠ z in 𝓝 (0 : ℂ), a z = 0
  · left
    refine ⟨fun _ => 0, analyticAt_const, ?_⟩
    filter_upwards [nhdsWithin_le_nhds w852336] with s hs
    rw [hs, zero_div]
  obtain ⟨p, w026888, hua, w517213, hap⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w852336
  have w110145 : ∀ᶠ s in 𝓝 (0 : ℂ), w026888 s ≠ 0 := hua.continuousAt.eventually_ne w517213
  rcases le_or_gt q p with hqp | hpq
  · left
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    refine ⟨fun s => s ^ d * w026888 s / ub s, ((analyticAt_id.pow d).mul hua).div w108786 w216412, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds w122337,
      self_mem_nhdsWithin] with s h1 h2 h3 h4
    have w110434 : s ≠ 0 := h4
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul, pow_add]
    field_simp
  · right
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    refine ⟨fun s => s ^ (d + 1) * ub s / w026888 s, ((analyticAt_id.pow (d + 1)).mul w108786).div hua
      w517213, by simp, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hap, nhdsWithin_le_nhds hbq, nhdsWithin_le_nhds w122337,
      nhdsWithin_le_nhds w110145, self_mem_nhdsWithin] with s h1 h2 h3 w977972 h4
    have w110434 : s ≠ 0 := h4
    refine ⟨by simp [w110434, h3, w977972], ?_⟩
    rw [h1, h2]
    simp only [sub_zero, smul_eq_mul]
    rw [show p + d + 1 = p + (d + 1) by ring, pow_add]
    field_simp

theorem w208184 (w : ℂ → ℂ) (hw : AnalyticAt ℂ w 0) (hw0 : w 0 ≠ 0) :
    ∃ w425015 : ℂ → ℂ, AnalyticAt ℂ w425015 0 ∧ ∀ᶠ s in 𝓝 0, w221971 (w425015 s) = w s := by
  have h2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  refine ⟨fun s => (Complex.log (w 0) + Complex.log (w s / w 0)) / (2 * Real.pi * Complex.I),
    ?_, ?_⟩
  · apply AnalyticAt.div _ analyticAt_const h2
    apply analyticAt_const.add
    apply AnalyticAt.clog (hw.div analyticAt_const hw0)
    show w 0 / w 0 ∈ Complex.slitPlane
    rw [div_self hw0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hw.continuousAt.eventually_ne hw0] with s hs
    unfold w221971
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((Complex.log (w 0) + Complex.log (w s / w 0)) /
        (2 * Real.pi * Complex.I)) = Complex.log (w 0) + Complex.log (w s / w 0) by
      field_simp]
    rw [Complex.exp_add, Complex.exp_log hw0, Complex.exp_log (div_ne_zero hs hw0)]
    field_simp

theorem w098244 : IsOpen v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w273278 : IsPreconnected v017302 := by
  have h := (convex_halfSpace_gt Complex.imLm.isLinear (0 : ℝ)).isPreconnected
  have e : {w : ℂ | (0 : ℝ) < Complex.imLm w} = v017302 := by
    ext w
    simp [v017302]
  rwa [e] at h

theorem w218009 (y : ℝ) : ((y : ℂ) * Complex.I).im = y := by simp

theorem w334792 (hJ1 : w585370) (hJ2 : w153466) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L s = y s) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : v129527), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ w279962 : ℝ,
      ∀ u : ℂ, w279962 ≤ u.im → L (w221971 u ^ ((e * m : ℕ+) : ℕ)) = w478872 ((e' : ℂ) * u + v688623 φ (w221971 u)) := by
  obtain ⟨w416359, w551961⟩ := hJ2 (y 0)
  set z0 : ℂ := (w416359 : ℂ) with w948035
  have w333658 : z0 ∈ v017302 := by
    show 0 < (w416359 : ℂ).im
    simpa using w416359.im_pos
  have hAn : AnalyticOnNhd ℂ w478872 v017302 := hJ1.1.1.analyticOnNhd w098244
  have w571073 : w478872 z0 = y 0 := by rw [w948035, w018188, w551961]
  have hH : AnalyticAt ℂ (fun t => w478872 (z0 + t) - y 0) 0 := by
    have h1 : AnalyticAt ℂ (fun t : ℂ => z0 + t) 0 := by fun_prop
    exact ((hAn z0 w333658).comp_of_eq h1 (by simp)).sub analyticAt_const
  have w152520 : w478872 (z0 + 0) - y 0 = 0 := by rw [add_zero, w571073, sub_self]
  have w713276 : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), w478872 (z0 + t) - y 0 = 0 := by
    intro hz
    have hT : Tendsto (fun w => w - z0) (𝓝 z0) (𝓝 0) := by
      have h1 := ((continuous_sub_right z0).tendsto z0)
      rwa [sub_self] at h1
    have w000881 : w478872 =ᶠ[𝓝 z0] fun _ => y 0 := by
      filter_upwards [hT.eventually hz] with w hw
      rw [show z0 + (w - z0) = w by ring, sub_eq_zero] at hw
      exact hw
    have w214820 := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const w273278
      w333658 w000881
    obtain ⟨w279962, C, hY⟩ := hJ1.2.2.2.2.2
    set w491099 : ℝ := max (max w279962 1) ((C + Real.log ‖y 0‖ + 1) / (2 * Real.pi)) with hyv
    have hpos : 0 < 2 * Real.pi := by positivity
    have h1 : w279962 ≤ w491099 := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : 1 ≤ w491099 := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : (C + Real.log ‖y 0‖ + 1) / (2 * Real.pi) ≤ w491099 := le_max_right _ _
    rw [div_le_iff₀ hpos] at h3
    have hmem : ((w491099 : ℂ) * Complex.I) ∈ v017302 := by
      show 0 < ((w491099 : ℂ) * Complex.I).im
      rw [w218009]
      linarith
    have hb := (hY ((w491099 : ℂ) * Complex.I) (by rw [w218009]; exact h1)).2
    rw [w214820 hmem, w218009] at hb
    linarith
  obtain ⟨m0, ψ, hψ, w774950, hcomp⟩ := w298037 (fun t => w478872 (z0 + t) - y 0) (fun s => y s - y 0)
    hH (hy.sub analyticAt_const) w152520 (sub_self _) w713276
  refine ⟨m0, fun m => ?_⟩
  have hφ : AnalyticAt ℂ (fun s => z0 + ψ (s ^ (m : ℕ))) 0 :=
    analyticAt_const.add (w916815 ψ hψ m (PNat.ne_zero m))
  refine ⟨0, w401006 _ hφ, Or.inr ?_, ?_⟩
  · rw [w306671]
    show 0 < (z0 + ψ ((0 : ℂ) ^ (m : ℕ))).im
    rw [zero_pow (PNat.ne_zero m), w774950, add_zero]
    exact w333658
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ), L (s ^ ((m0 * m : ℕ+) : ℕ)) = w478872 (v688623 (w401006 _ hφ) s) := by
    filter_upwards [(w989685 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (w638082 _ hφ),
      nhdsWithin_le_nhds ((w075565 (m : ℕ) (PNat.ne_zero m)).eventually hcomp)]
      with s h1 h2 h3
    rw [h1, h2]
    simp only [sub_left_inj] at h3
    rw [h3, ← pow_mul, hN]
  obtain ⟨w279962, w597482⟩ := w548898 hP
  refine ⟨w279962, fun u hu => ?_⟩
  rw [Nat.cast_zero, zero_mul, zero_add]
  exact w597482 u hu

theorem w990401 (hJ1 : w585370) (L y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (hy0 : y 0 = 0)
    (hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), y s ≠ 0 ∧ L s = (y s)⁻¹) :
    ∃ e : ℕ+, ∀ m : ℕ+, ∃ (e' : ℕ) (φ : v129527), (0 < e' ∨ 0 < (ev φ).im) ∧ ∃ w279962 : ℝ,
      ∀ u : ℂ, w279962 ≤ u.im → L (w221971 u ^ ((e * m : ℕ+) : ℕ)) = w478872 ((e' : ℂ) * u + v688623 φ (w221971 u)) := by
  have w560493 : AnalyticAt ℂ w926984 0 := hJ1.2.2.2.1
  have hI0 : w926984 0 = 0 := hJ1.2.2.2.2.1
  obtain ⟨w279962, C, hY⟩ := hJ1.2.2.2.2.2
  have w713276 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), w926984 z = 0 := by
    intro hz
    obtain ⟨w590009, w722820⟩ := w054377 hz
    have h1 : w279962 ≤ ((max w279962 w590009 : ℝ) * Complex.I : ℂ).im := by
      rw [w218009]; exact le_max_left _ _
    have h2 : w590009 ≤ ((max w279962 w590009 : ℝ) * Complex.I : ℂ).im := by
      rw [w218009]; exact le_max_right _ _
    have h3 := (hY _ h1).1
    rw [w722820 _ h2, mul_zero] at h3
    exact zero_ne_one h3
  obtain ⟨m0, ψ, hψ, w774950, hcomp⟩ := w298037 w926984 y w560493 hy hI0 hy0 w713276
  have w501195 : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), ψ z = 0 := by
    intro hz
    have hE : ∀ᶠ s in 𝓝[≠] (0 : ℂ), False := by
      filter_upwards [nhdsWithin_le_nhds hz, nhdsWithin_le_nhds hcomp,
        (w989685 _ (PNat.ne_zero m0)).eventually hL] with s h1 h2 h3
      rw [h1, hI0] at h2
      exact h3.1 h2.symm
    obtain ⟨_, h⟩ := hE.exists
    exact h
  obtain ⟨k, w, hw, hw0, w692660⟩ := hψ.exists_eventuallyEq_pow_smul_nonzero_iff.mpr w501195
  have hk : k ≠ 0 := by
    rintro rfl
    have h1 := w692660.self_of_nhds
    rw [w774950, sub_zero, pow_zero, one_smul] at h1
    exact hw0 h1.symm
  obtain ⟨w425015, w018247, hee⟩ := w208184 w hw hw0
  refine ⟨m0, fun m => ?_⟩
  have hm : (m : ℕ) ≠ 0 := PNat.ne_zero m
  have hφ : AnalyticAt ℂ (fun s => w425015 (s ^ (m : ℕ))) 0 := w916815 w425015 w018247 m hm
  refine ⟨k * m, w401006 _ hφ, Or.inl (Nat.pos_of_ne_zero (mul_ne_zero hk hm)), ?_⟩
  have hN : ((m0 * m : ℕ+) : ℕ) = (m : ℕ) * (m0 : ℕ) := by rw [PNat.mul_coe, mul_comm]
  set B : ℝ := ‖w425015 0‖ + 1 with hB
  have w700477 : ∀ᶠ t in 𝓝 (0 : ℂ), ‖w425015 t‖ < B :=
    w018247.continuousAt.norm.tendsto.eventually_lt_const (by rw [hB]; linarith)
  have hTm := w075565 (m : ℕ) hm
  have hP : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      v688623 (w401006 _ hφ) s = w425015 (s ^ (m : ℕ)) ∧
      ψ (s ^ (m : ℕ)) = (s ^ (m : ℕ) - 0) ^ k • w (s ^ (m : ℕ)) ∧
      w221971 (w425015 (s ^ (m : ℕ))) = w (s ^ (m : ℕ)) ∧
      w926984 (ψ (s ^ (m : ℕ))) = y ((s ^ (m : ℕ)) ^ (m0 : ℕ)) ∧
      L (s ^ ((m0 * m : ℕ+) : ℕ)) = (y (s ^ ((m0 * m : ℕ+) : ℕ)))⁻¹ ∧
      ‖w425015 (s ^ (m : ℕ))‖ < B := by
    filter_upwards [nhdsWithin_le_nhds (w638082 _ hφ), nhdsWithin_le_nhds (hTm.eventually w692660),
      nhdsWithin_le_nhds (hTm.eventually hee), nhdsWithin_le_nhds (hTm.eventually hcomp),
      (w989685 _ (PNat.ne_zero (m0 * m))).eventually hL,
      nhdsWithin_le_nhds (hTm.eventually w700477)] with s h1 h2 h3 h4 h5 w911673
    exact ⟨h1, h2, h3, h4, h5.2, w911673⟩
  obtain ⟨w590009, w722820⟩ := w548898 hP
  refine ⟨max (max w590009 0) (w279962 + B), fun u hu => ?_⟩
  have hu1 : w590009 ≤ u.im := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu0 : 0 ≤ u.im := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : w279962 + B ≤ u.im := le_trans (le_max_right _ _) hu
  obtain ⟨h1, h2, h3, h4, h5, w911673⟩ := w722820 u hu1
  set q := w221971 u with hq
  set z : ℂ := ((k * m : ℕ) : ℂ) * u + v688623 (w401006 _ hφ) q with hz
  have w271078 : w221971 z = ψ (q ^ (m : ℕ)) := by
    rw [hz, w232222, w809623, h1, h3, h2, ← hq, sub_zero, smul_eq_mul, ← pow_mul, mul_comm k]
  have w967849 : w279962 ≤ z.im := by
    have e1 : z.im = ((k * m : ℕ) : ℝ) * u.im + (w425015 (q ^ (m : ℕ))).im := by
      rw [hz, h1, Complex.add_im, Complex.mul_im]
      simp
    have e2 : 1 ≤ ((k * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hk hm)
    have w694113 : u.im ≤ ((k * m : ℕ) : ℝ) * u.im := le_mul_of_one_le_left hu0 e2
    have w033666 : -‖w425015 (q ^ (m : ℕ))‖ ≤ (w425015 (q ^ (m : ℕ))).im :=
      neg_le_of_abs_le (Complex.abs_im_le_norm _)
    rw [e1]
    linarith
  have hj := (hY z w967849).1
  rw [w271078, h4, ← pow_mul, ← hN] at hj
  rw [h5]
  exact (eq_inv_of_mul_eq_one_left hj).symm

theorem w512646 (hJ1 : w585370) (hJ2 : w153466) : w342470 := by
  intro a b hb
  obtain ⟨a', ha', w741467, -⟩ := v153612 a
  obtain ⟨b', hb', hfb, -⟩ := v153612 b
  have hL : ∀ᶠ s in 𝓝[≠] (0 : ℂ), v688623 a s / v688623 b s = a' s / b' s := by
    filter_upwards [nhdsWithin_le_nhds w741467, nhdsWithin_le_nhds hfb] with s h1 h2
    rw [h1, h2]
  rcases w162685 a' b' ha' hb' (w785738 b hb b' hfb) with
    ⟨y, hy, hr⟩ | ⟨y, hy, hy0, hr⟩
  · refine w334792 hJ1 hJ2 (fun s => v688623 a s / v688623 b s) y hy ?_
    filter_upwards [hL, hr] with s h1 h2
    exact h1.trans h2
  · refine w990401 hJ1 (fun s => v688623 a s / v688623 b s) y hy hy0 ?_
    filter_upwards [hL, hr] with s h1 h2
    exact ⟨h2.1, h1.trans h2.2⟩

end w686204

theorem w379890 (hJ1 : w585370) (hJ2 : w153466) : w342470 := w686204.w512646 hJ1 hJ2

theorem w096638 (hJ1 : w585370) (hJ2 : w153466) : w645496 := ⟨w365976, w379890 hJ1 hJ2⟩

theorem w768544 : w342470 := w379890 w099071.J.w191729 w099071.J.w124687

theorem w492276 : w645496 := w096638 w099071.J.w191729 w099071.J.w124687

end

end w099071.P
