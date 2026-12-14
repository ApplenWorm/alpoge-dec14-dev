module
public import P.M35475
public import P.M79316
public import P.M52458

@[expose] public section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

theorem w750351 : w642778 := by
  intro K _ _ e P hP k
  set x : Fin (e + 1) → ℤ := fun j => k ^ (j : ℕ) with hx
  have hx0 : x ≠ 0 := fun h => by simpa [hx] using congrFun h 0
  have hsum : P.eval (k : K) = ∑ j : Fin (e + 1), P.coeff j * ((x j : ℤ) : K) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
    simp only [hx, Int.cast_pow]
    exact (Fin.sum_univ_eq_sum_range (fun i => P.coeff i * (k : K) ^ i) (e + 1)).symm
  have w895817 : w819823 ![P.eval (k : K)] ≤
      w819823 (fun j : Fin (e + 1) => P.coeff j) + Real.log (((e + 1 : ℕ) : ℝ) * w646365 x) := by
    rw [hsum]
    exact w191234 K (e + 1) _ x hx0
  have hk : 0 ≤ |(k : ℝ)| := abs_nonneg _
  have hsup : w646365 x ≤ (|(k : ℝ)| + 1) ^ e := by
    unfold w646365
    refine ciSup_le fun j => ?_
    simp only [hx, Int.cast_pow, abs_pow]
    calc |(k : ℝ)| ^ (j : ℕ) ≤ (|(k : ℝ)| + 1) ^ (j : ℕ) := pow_le_pow_left₀ hk (by linarith) _
      _ ≤ (|(k : ℝ)| + 1) ^ e := pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt)
  have w168018 : 1 ≤ w646365 x := w440734 x hx0
  have w463900 : Real.log (((e + 1 : ℕ) : ℝ) * w646365 x) ≤
      e * Real.log (|(k : ℝ)| + 1) + Real.log ((e : ℝ) + 1) := by
    have he : (0 : ℝ) < ((e + 1 : ℕ) : ℝ) := by positivity
    have h1 : Real.log (w646365 x) ≤ Real.log ((|(k : ℝ)| + 1) ^ e) :=
      Real.log_le_log (by linarith) hsup
    rw [Real.log_pow] at h1
    rw [Real.log_mul he.ne' (by linarith)]
    push_cast
    linarith
  linarith

end w439130.v447140.v804606
