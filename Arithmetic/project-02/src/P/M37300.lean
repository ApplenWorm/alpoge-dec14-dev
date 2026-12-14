module
public import P.M20204

@[expose] public section

noncomputable section
namespace w439130.V.w121505.w443164
open Matrix w439130.V.w564828
open Fintype (card)

private theorem w307759 (w : Option Nat.Primes) (x y : ℚ) : w440787 w (x * y) = w440787 w x * w440787 w y := by
  cases w with
  | none => simp [w440787, abs_mul]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [w440787, padicNorm.mul]

private theorem w089404 (w : Option Nat.Primes) : w440787 w 1 = 1 := by
  cases w with
  | none => simp [w440787]
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    simp [w440787]

private theorem w138965 (w : Option Nat.Primes) (x : ℚ) (n : ℕ) : w440787 w (x ^ n) = w440787 w x ^ n := by
  induction n with
  | zero => simp [w089404]
  | succ n ih => rw [pow_succ, w307759, ih, pow_succ]

private theorem w997271 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < w440787 w x := by
  cases w with
  | none => simpa [w440787] using hx
  | some q =>
    have : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (fun h => hx (padicNorm.zero_of_padicNorm_eq_zero h.symm))
    simpa [w440787] using h

theorem w764538 {ι κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] {x : ι → ℚ}
    {V : Matrix κ ι ℚ} {U : Matrix β ι ℚ} {G G' : ℝ} (hG : G' ≤ G) (h : w950587 x V U G) : w950587 x V U G' := by
  obtain ⟨o, ho, hs, hb⟩ := h
  exact ⟨o, ho, hG.trans hs, hb⟩

theorem w452329 {ι ι' κ β : Type} [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β] (x : ι → ℚ)
    (x' : ι' → ℚ) (V : Matrix κ ι ℚ) (U : Matrix β ι ℚ) (U' : Matrix β ι' ℚ) (G : ℝ) (c : Option Nat.Primes → ℚ)
    (hc : ∀ w, c w ≠ 0) (hfin : (Function.support fun w => c w - 1).Finite)
    (hlift : ∀ w (y : β → ℚ), w403795 w 1 x' (y ᵥ* U') → ∃ y' : κ → ℚ, w403795 w 1 x (y' ᵥ* V + (c w • y) ᵥ* U))
    (h : w950587 x V U G) : w950587 x' (w217348 ι') U' (G + card β * ∑ᶠ w, Real.log (w440787 w (c w))) := by
  obtain ⟨o, ho, hs, hb⟩ := h
  set l : Option Nat.Primes → ℝ := fun w => Real.log (w440787 w (c w)) with hl
  have w924282 : (Function.support l).Finite := by
    refine hfin.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [hl]
    rw [sub_eq_zero.1 h1, w089404, Real.log_one]
  have w063282 : (Function.support fun w => (card β : ℝ) * l w).Finite :=
    w924282.subset (Function.support_mul_subset_right _ _)
  refine ⟨fun w => o w + card β * l w, (ho.union w063282).subset (Function.support_add _ _), ?_, ?_⟩
  · rw [finsum_add_distrib ho w063282, ← mul_finsum]
    linarith
  · intro w C' C hC
    have w908846 : ∀ a, w403795 w 1 x' (C a ᵥ* U') := by
      intro a
      have := hC a
      have e : (C' * w217348 ι' + C * U') a = C a ᵥ* U' := by
        simp [w217348]
        rfl
      rwa [e] at this
    choose y' hy' using fun a => hlift w (C a) (w908846 a)
    have key := hb w (Matrix.of y') (c w • C) (by
      intro a
      have e : (Matrix.of y' * V + (c w • C) * U) a = y' a ᵥ* V + (c w • C a) ᵥ* U := by
        rfl
      rw [e]
      exact hy' a)
    rw [Matrix.det_smul, w307759, w138965] at key
    have hpos : 0 < w440787 w (c w) ^ card β := pow_pos (w997271 w (hc w)) _
    have w354342 : w440787 w (c w) ^ card β = Real.exp (card β * l w) := by
      simp only [hl]
      rw [← Real.log_pow, Real.exp_log hpos]
    rw [w354342] at key
    show w440787 w C.det ≤ Real.exp (-(o w + card β * l w))
    rw [show -(o w + card β * l w) = -o w - card β * l w by ring, Real.exp_sub]
    rw [le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (card β * l w)) (w440787 w C.det)]

end w439130.V.w121505.w443164
