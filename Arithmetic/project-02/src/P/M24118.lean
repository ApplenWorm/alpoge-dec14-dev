import P.M14858

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w255347 : w110772 := by
  intro hE hS hO hC hM L K _ _ _ _ X E φ e ζ d s hp
  obtain ⟨rep, rk, -, w269440⟩ := hC L K X E φ e ζ d s hp
  have mu := fun j => hM L K X E φ e ζ d s hp j
  have ol : orderOf φ ≤ 16 * d := hO L K X E φ e ζ d s hp
  have tot := (hE L K e ζ _ _ rep).1
  obtain ⟨c, hc⟩ := orderOf_dvd_of_pow_eq_one hp.pow
  have e0 := hp.pos
  rw [Ne, ← orderOf_eq_one_iff, w754151, v662275]
  generalize orderOf φ = n, v490912 ζ (pull X φ) (X.R 2 E) = μ, finrank L (X.R 2 E) = D at *
  subst hc
  have n0 := Nat.pos_of_mul_pos_right e0
  have c0 := Nat.pos_of_mul_pos_left e0
  have re : ∀ f : ℕ → ℕ, ∑ j ∈ range (n * c), μ j * f j = ∑ i ∈ range n, μ (i * c) * f (i * c) := fun f => by
    refine (sum_of_injOn (· * c) (fun i _ j _ h => Nat.eq_of_mul_eq_mul_right c0 h)
      (fun i hi => mem_range.2 (Nat.mul_lt_mul_of_pos_right (mem_range.1 hi) c0)) (fun j hj h => ?_)
      fun _ _ => rfl).symm
    by_contra h0
    obtain ⟨i, rfl⟩ := Nat.dvd_of_mul_dvd_mul_left n0 (mul_comm j n ▸ w269440 j (left_ne_zero_of_mul h0))
    exact h ⟨i, mem_coe.2 (mem_range.2 (lt_of_mul_lt_mul_left (mul_comm n c ▸ mem_range.1 hj) c.zero_le)),
      mul_comm _ _⟩
  have r1 := re fun _ => 1
  simp only [mul_one] at r1
  have r2 : ∑ j ∈ Ico 1 (n * c), μ j = ∑ i ∈ Ico 1 n, μ (i * c) := by
    rw [range_eq_Ico, range_eq_Ico, sum_eq_sum_Ico_succ_bot e0, sum_eq_sum_Ico_succ_bot n0, zero_mul] at r1
    exact add_left_cancel r1
  have n1 : (0 : ℝ) < n := Nat.cast_pos.2 n0
  have w080042 : ∑ j ∈ range (n * c), (μ j : ℝ) * ((j : ℝ) / (n * c : ℕ)) = (∑ i ∈ range n, μ (i * c) * i : ℕ) / n := by
    rw [← mul_div_mul_right _ _ (Nat.cast_pos.2 c0).ne', ← Nat.cast_mul, ← Nat.cast_mul, sum_mul,
      sum_congr rfl fun i _ => mul_assoc _ _ c, ← re fun j => j, Nat.cast_sum, sum_div]
    exact sum_congr rfl fun j _ => by rw [Nat.cast_mul (μ j), mul_div_assoc]
  rw [w080042, ← Nat.cast_sum, r2, ← mul_div_assoc, le_div_iff₀' n1, le_div_iff₀ n1]
  rcases eq_or_ne n 1 with rfl | h
  · simp
  obtain ⟨a, b⟩ := hS n D (fun i => μ (i * c)) (by omega) (by omega) (r1.symm.trans tot) fun i => mu _
  exact ⟨by exact_mod_cast a, fun _ h => by exact_mod_cast b (by omega)⟩

end w439130.w902588.w526801
