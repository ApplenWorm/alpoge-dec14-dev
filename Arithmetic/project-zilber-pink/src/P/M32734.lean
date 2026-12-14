import Mathlib
import P.M33870
import P.M62015
import P.M58045
import P.M70521
import P.M01456

namespace v648205
namespace w636409

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

noncomputable section

private lemma w820404 (F : ℂ → ℂ) (c : ℕ → ℂ) (m a b : ℕ) (Q A : ℝ)
    (hF : Core.w923874 F c m a b Q) (hA : 0 < A) (w556976 : 1 ≤ Q * A) :
    Core.w923874 (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) c m a b (Q * A) := by
  obtain ⟨hdiff, ⟨C, hC⟩, w579418, hQ, w639332, w463900⟩ := hF
  have hE : ∀ s : ℂ, ((A : ℝ) : ℂ) ^ (s / 2) = Complex.exp ((Real.log A : ℂ) * (s / 2)) := by
    intro s
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hA.ne'), Complex.ofReal_log hA.le]
  have w990265 : (fun s => F s * ((A : ℝ) : ℂ) ^ (s / 2)) =
      (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) := by
    funext s; rw [hE]
  rw [w990265]
  have w426862 : ∀ x : ℂ, HasDerivAt (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2)))
      (Complex.exp ((Real.log A : ℂ) * (x / 2)) * ((Real.log A : ℂ) * (1 / 2))) x := by
    intro x
    have h1 : HasDerivAt (fun s : ℂ => (Real.log A : ℂ) * (s / 2)) ((Real.log A : ℂ) * (1 / 2)) x :=
      ((hasDerivAt_id x).div_const 2).const_mul _
    exact h1.cexp
  have w402102 : Differentiable ℂ (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) :=
    fun x => (w426862 x).differentiableAt
  have w819175 : 0 ≤ C := by
    have h := hC 0
    have h2 : 0 ≤ C * Real.exp (C * ‖(0 : ℂ)‖ ^ (3 / 2 : ℝ)) := le_trans (norm_nonneg _) h
    exact nonneg_of_mul_nonneg_left h2 (Real.exp_pos _)
  refine ⟨hdiff.mul w402102, ?_, ?_, w556976, w639332, ?_⟩
  · set L := |Real.log A| with w842274
    have w262360 : 0 ≤ L := abs_nonneg _
    refine ⟨(C + L + 1) * Real.exp L, fun s => ?_⟩
    set t := ‖s‖ ^ (3 / 2 : ℝ) with w709570
    have w846707 : 0 ≤ t := Real.rpow_nonneg (norm_nonneg _) _
    have hst : ‖s‖ ≤ 1 + t := by
      rcases le_or_gt ‖s‖ 1 with h | h
      · linarith
      · have : ‖s‖ ^ (1 : ℝ) ≤ ‖s‖ ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h.le (by norm_num)
        rw [Real.rpow_one] at this
        linarith
    have w052936 : ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖ ≤ Real.exp L * Real.exp (L * t) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have w795422 : ((Real.log A : ℂ) * (s / 2)).re = Real.log A * (s.re / 2) := by
        simp [Complex.mul_re, Complex.div_re]
      rw [w795422]
      have h1 : Real.log A * (s.re / 2) ≤ L * ‖s‖ := by
        have h2 : |Real.log A * (s.re / 2)| ≤ L * ‖s‖ := by
          rw [abs_mul, w842274]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_div]
          have := Complex.abs_re_le_norm s
          have w209487 : |(2 : ℝ)| = 2 := by norm_num
          rw [w209487]
          linarith [norm_nonneg s]
        exact le_trans (le_abs_self _) h2
      have h3 : L * ‖s‖ ≤ L * (1 + t) := mul_le_mul_of_nonneg_left hst w262360
      nlinarith
    have hFn := hC s
    rw [norm_mul]
    have w242677 : 1 ≤ Real.exp L := Real.one_le_exp w262360
    have hK1 : C ≤ (C + L + 1) * Real.exp L := by nlinarith
    have hK2 : C + L ≤ (C + L + 1) * Real.exp L := by nlinarith
    calc ‖F s‖ * ‖Complex.exp ((Real.log A : ℂ) * (s / 2))‖
        ≤ (C * Real.exp (C * t)) * (Real.exp L * Real.exp (L * t)) :=
          mul_le_mul hFn w052936 (norm_nonneg _) (mul_nonneg w819175 (Real.exp_pos _).le)
      _ = (C * Real.exp L) * Real.exp ((C + L) * t) := by
          rw [add_mul, Real.exp_add]; ring
      _ ≤ ((C + L + 1) * Real.exp L) * Real.exp (((C + L + 1) * Real.exp L) * t) := by
          apply mul_le_mul _ _ (Real.exp_pos _).le (by positivity)
          · exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
          · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hK2 w846707)
  · intro s hs
    apply w579418 s
    rcases mul_eq_zero.mp hs with h | h
    · exact h
    · exact absurd h (Complex.exp_ne_zero _)
  · intro s hs
    have hFs : F s ≠ 0 := by
      intro h
      have := w579418 s h
      linarith
    have w763908 : (fun s => F s * Complex.exp ((Real.log A : ℂ) * (s / 2))) =
        F * (fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) := rfl
    rw [w763908, logDeriv_mul (f := F) (g := fun s : ℂ => Complex.exp ((Real.log A : ℂ) * (s / 2))) s hFs
      (Complex.exp_ne_zero _) (hdiff s) (w402102 s), w463900 s hs, logDeriv_apply, (w426862 s).deriv]
    have w307765 : Q ≠ 0 := by linarith
    unfold Core.w736482
    rw [Real.log_mul w307765 hA.ne']
    field_simp [Complex.exp_ne_zero]
    push_cast
    ring

theorem w990349 (hL : w740790) (hFE : w230043) (hO : w784830) (K L : Type)
    [Field K] [NumberField K] [Field L] [NumberField L] :
    Core.w923874
      (fun s => v481545.w700534 hFE K s * (((|(discr L : ℝ)| / |(discr K : ℝ)| : ℝ)) : ℂ) ^ (s / 2))
      (fun n => (v481545.w253713 K n : ℂ)) 1 (nrRealPlaces K + nrComplexPlaces K)
      (nrComplexPlaces K) |(discr L : ℝ)| := by
  have hK0 : (discr K : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero K
  have w262360 : (discr L : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have w541066 : 0 < |(discr K : ℝ)| := abs_pos.mpr hK0
  have w445726 : 0 < |(discr L : ℝ)| := abs_pos.mpr w262360
  have w556976 : |(discr K : ℝ)| * (|(discr L : ℝ)| / |(discr K : ℝ)|) = |(discr L : ℝ)| := by
    field_simp
  have w831488 : 1 ≤ |(discr L : ℝ)| := by
    have h : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h2 : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := by push_cast; rfl
    rw [← h2]; exact_mod_cast h
  have key := w820404 _ _ _ _ _ _ _
    (v481545.w595365 hL hFE hO K) (div_pos w445726 w541066) (by rw [w556976]; exact w831488)
  rw [w556976] at key
  exact key

end

end w636409
end v648205
