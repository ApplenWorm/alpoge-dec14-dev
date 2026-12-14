import Mathlib
import P.M14833

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem w824553 (x : ℂ) (k : ℤ) : w221971 (x - k) = w221971 x := by
  unfold w221971
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x - k) =
      2 * Real.pi * Complex.I * x + (-k : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem w327725 (k : ℤ) {w : ℂ} (hw : w ∈ v017302) : w091073 (ModularGroup.T ^ k) w = w + k := by
  have h := w523531 (ModularGroup.T ^ k) ⟨w, hw⟩
  rw [ModularGroup.coe_T_zpow_smul_eq] at h
  exact h

theorem w463734 (M : ℕ+) (w223984 : ℝ) (w : ℂ) (a : ℝ) (ha : a * M = w.re) :
    (M : ℂ) * (((a : ℝ) : ℂ) + Complex.I * ((w.im / M - w223984 : ℝ) : ℂ)) +
      Complex.I * ((M : ℂ) * w223984) = w := by
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast PNat.ne_zero M
  apply Complex.ext
  · simp
    linarith [mul_comm a (M : ℝ)]
  · simp
    field_simp
    ring

theorem w661926 : w278384 1 (w686204.w401006 w926984 w099071.J.w191729.2.2.2.1) := by
  intro p hp w000881
  have hJ1 := w099071.J.w191729
  obtain ⟨w279962, C, w597482⟩ := hJ1.2.2.2.2.2
  have hfB := w686204.w638082 w926984 hJ1.2.2.2.1
  have hf1 : v688623 (1 : v129527) =ᶠ[𝓝 0] 1 := w847654 _ _ rfl
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp (w000881.and (hfB.and hf1))
  obtain ⟨w441833, w104686, w834269⟩ := w803120 hε
  set Y' := max (max w441833 w279962) 0 with hY'
  have w432456 : ∀ z : ℂ, Y' < z.im → p.eval (w478872 z) = 0 := by
    intro z hz
    have h1 : w441833 ≤ z.im := by linarith [le_max_left w441833 w279962, le_max_left (max w441833 w279962) 0]
    have h2 : w279962 ≤ z.im := by linarith [le_max_right w441833 w279962, le_max_left (max w441833 w279962) 0]
    obtain ⟨hn, hB, w860464⟩ := hb (show dist (w221971 z) 0 < ε by rw [dist_zero_right]; exact w834269 z h1)
    have hB' : v688623 (w686204.w401006 w926984 hJ1.2.2.2.1) (w221971 z) = w926984 (w221971 z) := hB
    have w291770 : v688623 (1 : v129527) (w221971 z) = 1 := w860464
    have hj := (w597482 z h2).1
    have w713276 : w926984 (w221971 z) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    have hn2 : ¬(v688623 (w686204.w401006 w926984 hJ1.2.2.2.1) (w221971 z) ≠ 0 ∧
        p.eval (v688623 (1 : v129527) (w221971 z) / v688623 (w686204.w401006 w926984 hJ1.2.2.2.1) (w221971 z)) ≠ 0) := hn
    rw [hB', w291770] at hn2
    have w107972 : 1 / w926984 (w221971 z) = w478872 z := by
      rw [one_div]
      exact (eq_inv_of_mul_eq_one_left hj).symm
    rw [w107972] at hn2
    by_contra hc
    exact hn2 ⟨w713276, hc⟩
  have hUo : IsOpen {z : ℂ | Y' < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have w959747 : {z : ℂ | Y' < z.im} ⊆ v017302 := fun z hz => by
    show 0 < z.im
    have : (0 : ℝ) ≤ Y' := le_max_right _ _
    exact lt_of_le_of_lt this hz
  have hUne : ({z : ℂ | Y' < z.im}).Nonempty := ⟨Complex.I * ((Y' + 1 : ℝ) : ℂ), by simp⟩
  refine w297859 hJ1 hUo w959747 hUne ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨z, hz, rfl⟩
  exact w432456 z hz

theorem w179240 (w137321 : w740084) : w625609 := by
  classical
  intro n V i hi
  have hJ1 := w099071.J.w191729
  obtain ⟨w279962, C, w597482⟩ := hJ1.2.2.2.2.2
  set w260298 := w686204.w401006 w926984 hJ1.2.2.2.1 with w170184
  obtain ⟨M, w236140, -, w359813⟩ := v537254 w137321 V i hi 1 w260298 w661926
  have w646646 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hMr : (0 : ℝ) < M := by exact_mod_cast PNat.pos M
  have hfB := w686204.w638082 w926984 hJ1.2.2.2.1
  have hf1 : v688623 (1 : v129527) =ᶠ[𝓝 0] 1 := w847654 _ _ rfl
  obtain ⟨w873955, w316566, hb1⟩ := Metric.eventually_nhds_iff.mp (hfB.and hf1)
  obtain ⟨w441833, -, w834269⟩ := w803120 w316566
  set w223984 := max w236140 1 with w389297
  have w387280 : 1 ≤ w223984 := le_max_right _ _
  set w806037 : ℂ → ℂ := fun _ => Complex.I * ((M : ℂ) * w223984) with w572261
  have w685386 : ∀ q, (w806037 q).im = M * w223984 := fun q => by simp [w572261]
  obtain ⟨w469781, w866076, w804653⟩ := w359813 w223984 (le_max_left _ _) M w806037 (differentiableOn_const _)
    ⟨‖Complex.I * ((M : ℂ) * w223984)‖, fun _ _ => le_rfl⟩
    ⟨M * w223984, by positivity, fun q _ => (w685386 q).ge⟩
  obtain ⟨w844017, w706453⟩ := w895016 hJ1 w469781 V.G
  set w056195 := max w844017 1 with w416002
  have w507788 : 1 ≤ w056195 := le_max_right _ _
  set Y := max (M * (w056195 + w223984)) (max w441833 w279962) with w850221
  have w211779 : ∀ β ∈ w469781, ∀ u : ℂ, β.β u i = (M : ℂ) * u + Complex.I * ((M : ℂ) * w223984) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := w866076 β hβ
    simp [w558414.β, he, hφ, w572261]
  have w309297 : ∀ β ∈ w469781, ∀ w : ℂ, M * w223984 < w.im → ∃ u ∈ v017302, β.β u i = w := by
    intro β hβ w hw
    refine ⟨((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - w223984 : ℝ) : ℂ), ?_, ?_⟩
    · show 0 < (((w.re / M : ℝ) : ℂ) + Complex.I * ((w.im / M - w223984 : ℝ) : ℂ)).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, one_mul, zero_add]
      rw [sub_pos, lt_div_iff₀ hMr]
      linarith
    · rw [w211779 β hβ]
      exact w463734 M w223984 w _ (by field_simp)
  have w257393 : ∀ β ∈ w469781, ∀ u : ℂ, w056195 ≤ u.im → w289926 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine w167382 V β i (fun k hk => ?_) ?_ (w706453 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := w866076 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [w558414.β, he, hw]⟩
    · have hUo : IsOpen {w : ℂ | M * w223984 < w.im} := isOpen_lt continuous_const Complex.continuous_im
      have w959747 : {w : ℂ | M * w223984 < w.im} ⊆ v017302 := fun w hw => by
        show 0 < w.im
        have : (0 : ℝ) ≤ M * w223984 := by positivity
        exact lt_of_le_of_lt this hw
      have hUne : ({w : ℂ | M * w223984 < w.im}).Nonempty :=
        ⟨Complex.I * ((M * w223984 + 1 : ℝ) : ℂ), by simp⟩
      refine (w297859 hJ1 hUo w959747 hUne).mono (Set.image_mono ?_)
      intro w hw
      obtain ⟨u, hu, w522971⟩ := w309297 β hβ w hw
      exact ⟨u, hu, w522971⟩
  have w167856 : M * (w056195 + w223984) ≤ Y := le_max_left _ _
  refine ⟨Y, ↑(w469781.filter (fun β => Over β V)), Finset.finite_toSet _, fun β hβ => ?_, ?_,
    fun β hβ w hw => w309297 β (Finset.mem_filter.mp hβ).1 w ?_⟩
  · obtain ⟨w850534, hO⟩ := Finset.mem_filter.mp hβ
    refine ⟨hO, ?_⟩
    rw [(w866076 β w850534).1]
    exact PNat.pos M
  · intro z hz hV hzi
    have w867626 : w279962 ≤ (z i).im := by linarith [le_max_right w441833 w279962, le_max_right (M * (w056195 + w223984)) (max w441833 w279962)]
    have w717727 : w441833 ≤ (z i).im := by linarith [le_max_left w441833 w279962, le_max_right (M * (w056195 + w223984)) (max w441833 w279962)]
    set x := (z i).re / M with w099048
    set w219224 : ℤ := ⌊x⌋ * ((M : ℕ) : ℤ) with w320623
    set u : ℂ := ((Int.fract x : ℝ) : ℂ) + Complex.I * (((z i).im / M - w223984 : ℝ) : ℂ) with w657862
    have hfr : Int.fract x * M = (z i - w219224).re := by
      rw [Complex.sub_re, Complex.intCast_re, w320623]
      push_cast
      rw [← Int.self_sub_floor, w099048]
      field_simp
    have hzu : (M : ℂ) * u + Complex.I * ((M : ℂ) * w223984) = z i - w219224 := by
      have h := w463734 M w223984 (z i - w219224) (Int.fract x) hfr
      rw [Complex.sub_im, Complex.intCast_im, sub_zero] at h
      exact h
    have w980379 : u.im = (z i).im / M - w223984 := by simp [w657862]
    have w325884 : w056195 ≤ u.im := by
      rw [w980379, le_sub_iff_add_le, le_div_iff₀ hMr]
      linarith
    have hu0 : 0 < u.im := by linarith
    have w020529 : u ∈ R := ⟨by simp [w657862, Int.fract_nonneg], by
      have h := (Int.fract_lt_one x).le
      simpa [w657862] using h, by linarith⟩
    have hq : w221971 (u + Complex.I * w223984) ^ (M : ℕ) = w221971 (z i) := by
      rw [← w824553 (z i) w219224, ← hzu, ← add_zero ((M : ℂ) * u + _), show
        (M : ℂ) * u + Complex.I * ((M : ℂ) * w223984) + 0 = ((M : ℕ) : ℂ) * (u + Complex.I * w223984) + 0 by
          push_cast
          ring, w339623]
      simp [w221971]
    have ht : dist (w221971 (z i)) 0 < w873955 := by
      rw [dist_zero_right]
      exact w834269 _ w717727
    obtain ⟨hB1, w206190⟩ := hb1 ht
    have w820070 : v688623 w260298 (w221971 (z i)) = w926984 (w221971 (z i)) := hB1
    have w160350 : v688623 (1 : v129527) (w221971 (z i)) = 1 := w206190
    have hj := (w597482 (z i) w867626).1
    have w713276 : w926984 (w221971 (z i)) ≠ 0 := fun h => by rw [h, mul_zero] at hj; exact zero_ne_one hj
    obtain ⟨β, hβ, hg⟩ := w804653 z hz hV u hu0 (by rw [hq, w820070]; exact w713276)
      (by rw [hq, w820070, w160350, one_div]; exact eq_inv_of_mul_eq_one_left hj)
    choose g hg' using hg
    let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then ModularGroup.T ^ w219224 else g k h
    have w554253 : z = v089970 γ (β.β u) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [v089970, γ, dif_pos rfl]
        rw [w327725 w219224 (w857373 β hu0 _), w211779 β hβ u, hzu]
        ring
      · simp only [v089970, γ, dif_neg hk]
        exact hg' k hk
    have w934321 : w289926 (β.β u) ∈ V.V := by
      rw [← w732839 hJ1 γ (fun k => w857373 β hu0 k), ← w554253]
      exact hV
    refine ⟨β, Finset.mem_filter.mpr ⟨hβ, w257393 β hβ u w325884 w934321⟩, u, w020529, γ, ?_, w554253⟩
    simp only [γ, dif_pos rfl]
    exact Subgroup.zpow_mem_zpowers _ _
  · have : (0 : ℝ) ≤ M * w056195 := by positivity
    nlinarith

end

end w099071.P.w171634

namespace w099071.P

theorem w953067 (w846345 : w710860) : w239012 :=
  ⟨w171634.w915058 w846345.2.2, w171634.w179240 w846345.2.2⟩

end w099071.P
