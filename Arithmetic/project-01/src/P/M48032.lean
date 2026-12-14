import P.M05640
import P.M81494
set_option autoImplicit false

namespace w341306.w618655
open NumberField Height Real Module w169200

theorem w240559 : w251307 → w969249 := by
  intro cs b c m p N ι K _ _ _ y τ u J ξ f w246440 w841755 w314287 w085608 t0 n0 h h' hy
  classical
  choose a ha using v467638 cs w085608 t0 (fun j => (n0 j).2.1) h
  choose a' t ht ha' using fin cs w314287 w085608 t0 n0 h h' hy
  have M0 : 0 < N * b.factorial := Nat.mul_pos w314287 b.factorial_pos
  obtain ⟨s₁, h₁⟩ := v241572 (fun i => f * v122109 τ i) fun i => mul_ne_zero w085608 (w429480 t0 i)
  obtain ⟨s₂, h₂⟩ := v241572 J fun j => (n0 j).2.1
  obtain ⟨s₃, h₃⟩ := v241572 (fun q : Fin c × Fin p => u q.1 q.2) fun q => (n0 q.1).2.2 q.2
  obtain ⟨s₄, h₄⟩ := v241572 (fun _ : Unit => ((N * b.factorial : ℕ) : K)) fun _ => Nat.cast_ne_zero.2 M0.ne'
  have k := v050269 (fun i => f * v122109 τ i) (fun i => mul_ne_zero w085608 (w429480 t0 i)) _ _ (s₁ ∪ s₂ ∪ s₃ ∪ s₄)
    (fun w q => h₁ w fun e => q (by simp [e])) ha ha'
  have e : logHeight (fun i => f * v122109 τ i) = logHeight (v122109 τ) := by
    rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, ← mulHeight_smul_eq_mulHeight (v122109 τ) w085608]
    rfl
  have sl := w911182 M0 (s₁ ∪ s₂ ∪ s₃ ∪ s₄) fun w q => h₄ w (fun e => q (by simp [e])) ()
  have nu := mul_le_mul_of_nonneg_left (v952775 w246440 w841755 w314287) (Nat.cast_nonneg (α := ℝ) (finrank ℚ K))
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  refine ⟨a, a', ?_⟩
  have fs : ∑ w : InfinitePlace K, w.mult * log (w (J (a w))) + ∑ w ∈ s₁ ∪ s₂ ∪ s₃ ∪ s₄, (log (w (J (a' w))) - t w) ≤
      w439130.V.w449595 J u a a' := by
    rw [w439130.V.w449595, finsum_eq_sum_of_support_subset (s := s₁ ∪ s₂ ∪ s₃ ∪ s₄) _ fun w q => by
      by_contra r
      refine q ?_
      have r2 := h₂ w (fun e => r (by simp [e])) (a' w)
      have w080042 := fun i => h₃ w (fun e => r (by simp [e])) (a' w, i)
      simp only at w080042
      simp only [r2, w080042, log_one, ne_eq, not_true, exists_false, if_false, sub_zero]]
    refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => sub_le_sub_left ?_ _)
    split_ifs with q
    · obtain e | ⟨-, e⟩ := ht w
      · exact e.ge
      · exact q.elim fun i n => (n (e i)).elim
    · obtain e | ⟨e, -⟩ := ht w
      · exact e ▸ w986438 w
      · exact e.ge
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl] at k
  simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (m : ℝ), ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum,
    InfinitePlace.sum_mult_eq] at k
  nlinarith [mul_le_mul_of_nonneg_left fs m0]

end w341306.w618655
