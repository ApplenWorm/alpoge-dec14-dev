import Mathlib
import P.M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w652463

open Complex Metric Polynomial

theorem w232222 (u v : ℂ) : w099071.w221971 (u + v) = w099071.w221971 u * w099071.w221971 v := by
  unfold w099071.w221971
  rw [mul_add, Complex.exp_add]

theorem w022354 (k : ℕ) (v : ℂ) : w099071.w221971 ((k : ℂ) * v) = w099071.w221971 v ^ k := by
  unfold w099071.w221971
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem w732486 (u : ℂ) (m : ℕ) : w099071.w221971 (u + m) = w099071.w221971 u := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.cast_succ, ← add_assoc, w099071.w764173, ih]

theorem w657218 {u : ℂ} (hu : u ∈ w099071.v017302) : w099071.w221971 u ∈ ball (0 : ℂ) 1 := by
  have h : 0 < u.im := hu
  rw [mem_ball_zero_iff, w099071.w682405]
  have := Real.pi_pos
  calc Real.exp (-2 * Real.pi * u.im) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    _ = 1 := Real.exp_zero

theorem w428895 : Differentiable ℂ w099071.w221971 := by
  unfold w099071.w221971
  fun_prop

theorem w590341 : (Set.range (fun m : ℕ => w099071.w221971 (Complex.I * ((m : ℂ) + 1)))).Infinite := by
  apply Set.infinite_range_of_injective
  intro a b hab
  have h := congrArg (fun z : ℂ => ‖z‖) hab
  simp only [w099071.w682405] at h
  have h2 := Real.exp_injective h
  have hpi := Real.pi_pos
  simpa [hpi.ne'] using h2

theorem w938114 {δ : ℕ} (c : Fin (δ + 1) → ℂ) (S : Set ℂ) (hS : S.Infinite)
    (h : ∀ z ∈ S, ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) = 0) : ∀ i, c i = 0 := by
  set p : ℂ[X] := ∑ i : Fin (δ + 1), C (c i) * X ^ (i : ℕ) with hp
  have w000881 : ∀ z, p.eval z = ∑ i : Fin (δ + 1), c i * z ^ (i : ℕ) := by
    intro z
    simp [hp, eval_finsetSum]
  have h0 : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    exact hS.mono (fun z hz => by
      show p.IsRoot z
      rw [IsRoot, w000881]
      exact h z hz)
  intro i
  have hc := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    rw [if_neg]
    exact fun h => hj (Fin.ext h.symm)
  · simp

end w099071.A.w652463

namespace w099071.A

open w099071.A.w652463

theorem w011425 : w099071.A.w648967 := by
  intro δ φ h i u hu
  have hS : (Set.range (fun m : ℕ => u + (m : ℂ))).Infinite :=
    Set.infinite_range_of_injective (fun a b hab => by simpa using hab)
  refine w938114 (fun i => φ i (w099071.w221971 u)) _ hS ?_ i
  rintro z ⟨m, rfl⟩
  have hm : u + (m : ℂ) ∈ w099071.v017302 := by
    have h0 : 0 < u.im := hu
    show 0 < (u + (m : ℂ)).im
    simpa using h0
  have hz := h _ hm
  rw [w732486] at hz
  rw [← hz]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

end w099071.A
