module
public import P.M24752

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

namespace w883580
open w357961

namespace w020183

theorem w177348 (sc : w816080) : sc.lo ≤ sc.Y ∧ 7 ≤ sc.Y := by
  have w713276 : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.w654244
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := w713276
  obtain ⟨h1, h2⟩ := sc.w694196 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.w899016 P hP
  exact ⟨h1.trans h2, h7.trans h2⟩

theorem w971371 (sc : w816080) : (sc.n : ℝ) ≤ sc.T := by
  have hY := (w177348 sc).2
  have w463900 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  have hn : (0 : ℝ) ≤ sc.n := by positivity
  nlinarith [sc.w746105]

theorem w551011 {β T : ℝ} (hβ : 1 ≤ β) (hT : 0 ≤ T) {m : ℕ} (hm : 1 ≤ m) :
    β * T ^ m ≤ (β * T) ^ m := by
  rw [mul_pow]
  gcongr
  exact le_self_pow₀ hβ (by omega)

theorem w601877 {ω : v052466} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.v820467 Y ζ) (hζ : ζ ≤ ζ') : ω.v820467 Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (by gcongr)⟩

theorem w524386 {T : ℝ} (hT : 100 ≤ T) :
    100 * T ≤ T ^ 2 ∧ 1600 * T ≤ T ^ 3 ∧ 10 ^ 6 * T ≤ T ^ 5 ∧ 100 * T ^ 2 ≤ T ^ 20 := by
  have h0 : 0 ≤ T := by linarith
  have h1 : 1 ≤ T := by linarith
  have h2 : 100 * T ≤ T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hT h0
  have h3 : 10 ^ 4 * T ≤ T ^ 3 := by
    have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 100 by norm_num)
    nlinarith
  refine ⟨h2, by linarith, ?_, ?_⟩
  · have h4 : 100 ≤ T ^ 2 := by nlinarith
    calc 10 ^ 6 * T = 100 * (10 ^ 4 * T) := by ring
      _ ≤ T ^ 2 * T ^ 3 := mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = T ^ 5 := by ring
  · calc 100 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ T ^ 20 := pow_le_pow_right₀ h1 (by norm_num)

end w020183
end w883580
