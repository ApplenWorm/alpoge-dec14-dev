module

public import Mathlib

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology Set

noncomputable def w507377 (T v : ℝ) : ℝ :=
  4 * max (1 - rexp (T - v)) 0 ^ 3

noncomputable def w162592 (T v : ℝ) : ℝ :=
  12 * max (1 - rexp (T - v)) 0 ^ 2 * rexp (T - v)

theorem w512036 (z : ℝ) :
    HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max z 0 ^ 2) z := by
  have w713276 : ∀ y ≠ (0 : ℝ), HasDerivAt (fun z : ℝ => max z 0 ^ 3) (3 * max y 0 ^ 2) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with h | h
    · have w000881 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [eventually_lt_nhds h] with z hz
        simp [max_eq_right hz.le]
      rw [max_eq_right h.le]
      simpa using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq w000881
    · have w000881 : (fun z : ℝ => max z 0 ^ 3) =ᶠ[𝓝 y] fun z => z ^ 3 := by
        filter_upwards [eventually_gt_nhds h] with z hz
        simp [max_eq_left hz.le]
      rw [max_eq_left h.le]
      convert (hasDerivAt_pow 3 y).congr_of_eventuallyEq w000881 using 1
  rcases eq_or_ne z 0 with rfl | hz
  · exact hasDerivAt_of_hasDerivAt_of_ne w713276 (by fun_prop) (by fun_prop)
  · exact w713276 z hz

theorem w697705 (T v : ℝ) : HasDerivAt (w507377 T) (w162592 T v) v := by
  have w660186 : HasDerivAt (fun v => 1 - rexp (T - v)) (rexp (T - v)) v := by
    simpa using (((hasDerivAt_id v).const_sub T).exp).const_sub 1
  convert ((w512036 _).comp v w660186).const_mul 4 using 1
  · ext w
    simp [w507377, Function.comp]
  · simp only [w162592]
    ring

theorem w558264 (T : ℝ) : Continuous (w507377 T) := by
  unfold w507377
  fun_prop

theorem w962604 (T : ℝ) : Continuous (w162592 T) := by
  unfold w162592
  fun_prop

theorem w441350 {T v : ℝ} (h : v ≤ T) : w507377 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [w507377, max_eq_right h1]

theorem w789861 {T v : ℝ} (h : v ≤ T) : w162592 T v = 0 := by
  have h1 : 1 - rexp (T - v) ≤ 0 := by
    have := Real.one_le_exp (sub_nonneg.2 h)
    linarith
  simp [w162592, max_eq_right h1]

theorem w736403 (T v : ℝ) :
    0 ≤ max (1 - rexp (T - v)) 0 ∧ max (1 - rexp (T - v)) 0 ≤ 1 :=
  ⟨le_max_right _ _, max_le (by linarith [Real.exp_pos (T - v)]) zero_le_one⟩

theorem w372173 (T v : ℝ) : 0 ≤ w507377 T v ∧ w507377 T v ≤ 4 := by
  obtain ⟨h0, h1⟩ := w736403 T v
  have h3 : max (1 - rexp (T - v)) 0 ^ 3 ≤ 1 := pow_le_one₀ h0 h1
  exact ⟨by unfold w507377; positivity, by unfold w507377; linarith⟩

theorem w073138 (T v : ℝ) :
    0 ≤ w162592 T v ∧ w162592 T v ≤ 12 * rexp (T - v) := by
  obtain ⟨h0, h1⟩ := w736403 T v
  have h2 : max (1 - rexp (T - v)) 0 ^ 2 ≤ 1 := pow_le_one₀ h0 h1
  have he := Real.exp_pos (T - v)
  refine ⟨by unfold w162592; positivity, ?_⟩
  unfold w162592
  nlinarith

theorem w058501 {t t' : ℝ} (h : t ≤ t') (v : ℝ) :
    0 ≤ w507377 t v - w507377 t' v ∧ w507377 t v - w507377 t' v ≤ 12 * rexp (t' - v) := by
  set α := rexp (t - v)
  set β := rexp (t' - v)
  have hαβ : α ≤ β := Real.exp_le_exp.2 (by linarith)
  have hα : 0 < α := Real.exp_pos _
  set a := max (1 - α) 0
  set b := max (1 - β) 0
  have ha0 : 0 ≤ a := le_max_right _ _
  have w055743 : 0 ≤ b := le_max_right _ _
  have w350689 : a ≤ 1 := max_le (by linarith) zero_le_one
  have hba : b ≤ a := max_le_max (by linarith) le_rfl
  have hab : a - b ≤ β - α := by
    rcases le_or_gt 0 (1 - β) with h1 | h1
    · have : b = 1 - β := max_eq_left h1
      have : a = 1 - α := max_eq_left (by linarith)
      linarith
    · have : b = 0 := max_eq_right h1.le
      have : a ≤ max (β - α) 0 := max_le_max (by linarith) le_rfl
      have : max (β - α) 0 = β - α := max_eq_left (by linarith)
      linarith
  have hsq : a ^ 2 + a * b + b ^ 2 ≤ 3 := by nlinarith
  have w570746 : a ^ 3 - b ^ 3 ≤ 3 * (a - b) := by
    have he : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsq (sub_nonneg.2 hba)]
  have hmono : b ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ w055743 hba 3
  simp only [w507377]
  constructor <;> nlinarith

theorem w161461 (T u : ℝ) : w507377 T (u + T) = w507377 0 u := by
  simp only [w507377]
  ring_nf

theorem w714665 (T u : ℝ) : w162592 T (u + T) = w162592 0 u := by
  simp only [w162592]
  ring_nf

end w883580
