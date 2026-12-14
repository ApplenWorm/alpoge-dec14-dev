module
public import P.M32268
public import P.M91978

@[expose] public section

namespace w439130.w409989.w451509

open w439130.w409989.w606353 in
theorem w498136 : w895276 := by
  intro c hT k hk N t ht
  have w256465 : (0 : ℝ) < (t : ℝ) ^ k := by
    have : (0 : ℝ) < t := by exact_mod_cast ht
    positivity
  have hB : 0 ≤ (w159980 k : ℝ) / (t : ℝ) ^ k := div_nonneg (Nat.cast_nonneg _) w256465.le
  have hstart : 1 ≤ w439628 c k := by simp [w439628]
  have key := w353936
    (fun m => Squarefree m ∧ ∀ i : ℕ, 1 ≤ i → i ≤ t → ¬ Squarefree (m + i))
    ((w159980 k : ℝ) / (t : ℝ) ^ k) hB (w439628 c k) hstart (fun x hx => by
      calc _ ≤ (w159980 k : ℝ) * x / (t : ℝ) ^ k := hT k hk x t hx ht
        _ = (w159980 k : ℝ) / (t : ℝ) ^ k * x := by ring) N
  calc _ ≤ 2 * ((w159980 k : ℝ) / (t : ℝ) ^ k) * N := key
    _ = 2 * (w159980 k : ℝ) * N / (t : ℝ) ^ k := by ring

end w439130.w409989.w451509
