module
public import P.M73343

@[expose] public section

namespace w439130.w409989

namespace w229696

private lemma w285300 : ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + Real.sqrt 5) / 2 + 1 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  nlinarith [h]

private lemma w158230 : 1 ≤ (1 + Real.sqrt 5) / 2 := by
  nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)]

private lemma w949960 : (1 + Real.sqrt 5) / 2 ≤ 2 := by
  have h : Real.sqrt 5 ≤ 3 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  linarith

private lemma w087824 (n : ℕ) :
    (Nat.fib (n + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ => simpa using w158230
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 1 = (k + 1) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add,
        w285300]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [w158230]) k
      rw [pow_succ] at h1
      nlinarith

private lemma w532572 (n : ℕ) :
    ((1 + Real.sqrt 5) / 2) ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp
    | 1, _ =>
      have : Nat.fib 3 = 2 := rfl
      rw [this]
      simpa using w949960
    | k + 2, ih =>
      have h0 := ih k (by omega)
      have h1 := ih (k + 1) (by omega)
      rw [show k + 2 + 2 = (k + 2) + 2 by ring, Nat.fib_add_two, Nat.cast_add, pow_add, w285300]
      rw [pow_succ] at h1
      nlinarith

end w229696

open w229696 in
theorem w757090 : w229696 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨?_, ?_⟩
  · rcases m with _ | k
    · have := w949960
      simp
      linarith
    · have hk := w532572 k
      have hsq : ((1 + Real.sqrt 5) / 2) ^ 2 ≤ 3 := by
        rw [w285300]
        linarith [w949960]
      have hpos : 0 ≤ ((1 + Real.sqrt 5) / 2) ^ k := pow_nonneg (by linarith [w158230]) k
      have hF : (0 : ℝ) ≤ Nat.fib (k + 2) := Nat.cast_nonneg _
      rw [show k + 1 + 1 = k + 2 by ring, pow_add]
      calc ((1 + Real.sqrt 5) / 2) ^ k * ((1 + Real.sqrt 5) / 2) ^ 2
          ≤ Nat.fib (k + 2) * 3 := mul_le_mul hk hsq (by positivity) hF
        _ = 3 * Nat.fib (k + 2) := by ring
  · calc (Nat.fib (m + 1) : ℝ) ≤ ((1 + Real.sqrt 5) / 2) ^ m := w087824 m
      _ ≤ ((1 + Real.sqrt 5) / 2) ^ (m + 1) := pow_le_pow_right₀ w158230 (by omega)

end w439130.w409989
