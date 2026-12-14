module
public import P.M88599

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

private lemma w246805 (U : SL(2, ℤ)) (z : ℍ) (h : U • z = z) :
    ((U.1 1 0 : ℤ) : ℂ) * (z : ℂ) ^ 2 + ((U.1 1 1 - U.1 0 0 : ℤ) : ℂ) * z - ((U.1 0 1 : ℤ) : ℂ) = 0 := by
  have h1 := congrArg (fun w : ℍ => (w : ℂ)) h
  simp only [coe_specialLinearGroup_apply, algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
    at h1
  have hd : ((U.1 1 0 : ℤ) : ℂ) * z + ((U.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro hd
    rw [hd, div_zero] at h1
    exact z.ne_zero h1.symm
  rw [div_eq_iff hd] at h1
  push_cast
  linear_combination -h1

private lemma w860449 (U : SL(2, ℤ)) (w754179 : U.1 1 0 = 0) (w254759 : U.1 0 1 = 0)
    (w206190 : U.1 1 1 = U.1 0 0) : U.1 = U.1 0 0 • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [w754179, w254759, w206190]

theorem w158596 (c : ℕ) (U : SL(2, ℤ)) (hU : U • w130661 c = w130661 c)
    (hns : ∀ s : ℤ, U.1 ≠ s • 1) :
    (c = 0 → U.1.trace = 1 ∨ U.1.trace = -1) ∧ (c ≠ 0 → U.1.trace = 0) := by
  have hq := w246805 U _ hU
  have w557112 : U.1 0 0 * U.1 1 1 - U.1 0 1 * U.1 1 0 = 1 := by
    have := U.2
    rwa [Matrix.det_fin_two] at this
  have w890153 := fun w754179 w254759 w206190 => hns _ (w860449 U w754179 w254759 w206190)
  rw [Matrix.trace_fin_two]
  refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hz : ((w130661 c : ℍ) : ℂ) = -1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp [w130661, hc]
    rw [hz] at hq
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hs : √3 ≠ 0 := by positivity
    have w795422 := congrArg Complex.re hq
    have w588651 := congrArg Complex.im hq
    simp [pow_two] at w795422 w588651
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hfe : (f : ℝ) - a = e := by
      have : ((f : ℝ) - a - e) * √3 = 0 := by linear_combination 2 * w588651
      have := (mul_eq_zero.mp this).resolve_right hs
      linarith
    have w311748 : f - a = e := by exact_mod_cast hfe
    have w341115 : √3 / 2 * (√3 / 2) = 3 / 4 := by linear_combination h3 / 4
    rw [w341115] at w795422
    have hb : (b : ℝ) = -e := by linarith
    have hb' : b = -e := by exact_mod_cast hb
    subst hb'
    have hf : f = a + e := by omega
    subst hf
    have ha : 3 * a ^ 2 ≤ 4 := by nlinarith [sq_nonneg (a + 2 * e)]
    have he : 3 * e ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * a + e)]
    have w350689 : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have he1 : -1 ≤ e ∧ e ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    obtain ⟨w350689, w158765⟩ := w350689
    obtain ⟨he1, w441559⟩ := he1
    interval_cases a <;> interval_cases e <;> simp_all
  · have hz : ((w130661 c : ℍ) : ℂ) = Complex.I := by
      simp [w130661, hc]
    rw [hz] at hq
    have w795422 := congrArg Complex.re hq
    have w588651 := congrArg Complex.im hq
    simp [pow_two] at w795422 w588651
    generalize U.1 0 0 = a at *
    generalize U.1 0 1 = b at *
    generalize U.1 1 0 = e at *
    generalize U.1 1 1 = f at *
    have hf : a = f := by
      have : (f : ℝ) - a = 0 := by linarith
      exact_mod_cast (sub_eq_zero.mp this).symm
    have hb : b = -e := by
      have : (b : ℝ) = -e := by linarith
      exact_mod_cast this
    subst hf hb
    by_cases he : e = 0
    · exact absurd (w890153 he (by simp [he]) rfl) id
    · have : 1 ≤ e ^ 2 := by
        rcases lt_or_gt_of_ne he with h | h <;> nlinarith
      have : a ^ 2 ≤ 0 := by nlinarith
      have : a = 0 := by nlinarith
      subst this
      simp

end w387988
