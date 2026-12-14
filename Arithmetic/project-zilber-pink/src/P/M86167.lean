import Mathlib
import P.M33870
import P.M62015

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

theorem w676478 (a N : ℕ) (ha : 2 ≤ a) :
    ∑ n ∈ Finset.Iic N, ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then Real.log a else 0) ≤
      Real.log N := by
  have hlt : ∀ k : ℕ, k < a ^ k := fun k => Nat.lt_pow_self (by omega)
  have w586911 : ∀ n ∈ Finset.Iic N,
      ∑ k ∈ Finset.Icc 1 n, (if a ^ k = n then Real.log a else 0) =
        ∑ k ∈ Finset.Icc 1 N, (if a ^ k = n then Real.log a else 0) := by
    intro n hn
    rw [Finset.mem_Iic] at hn
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      omega
    · intro k w578897 hk
      rw [Finset.mem_Icc] at hk w578897
      have w713276 : ¬ a ^ k = n := by
        intro h
        have h2 := hlt k
        rw [h] at h2
        omega
      simp [w713276]
  rw [Finset.sum_congr rfl w586911, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_Iic]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.Icc 1 N).filter (fun k => a ^ k ≤ N) ⊆ Finset.Icc 1 (Nat.log a N) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_Icc] at hk
    rw [Finset.mem_Icc]
    exact ⟨hk.1.1, Nat.le_log_of_pow_le (by omega) hk.2⟩
  have hcard : ((Finset.Icc 1 N).filter (fun k => a ^ k ≤ N)).card ≤ Nat.log a N := by
    have := Finset.card_le_card hsub
    simpa using this
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have w350689 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  calc (((Finset.Icc 1 N).filter (fun k => a ^ k ≤ N)).card : ℝ) * Real.log a
      ≤ (Nat.log a N : ℝ) * Real.log a :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg w350689)
    _ = Real.log ((a : ℝ) ^ Nat.log a N) := by rw [Real.log_pow]
    _ ≤ Real.log N := by
        apply Real.log_le_log (pow_pos ha0 _)
        exact_mod_cast Nat.pow_log_le_self a (by omega)

end

end w636409
end v648205
